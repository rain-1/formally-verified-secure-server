module Tls.X509Validity

module S = FStar.Seq
module U8 = FStar.UInt8
module Frame = Tls.PeerFinished
module TLV = Tls.CertificateDer
module Leaf = Tls.X509Leaf
module Signature = Tls.X509Signature
module Peer = Tls.PeerCertificate
open FStar.Mul

#set-options "--fuel 1 --ifuel 1 --split_queries always --z3rlimit 400"

private let days_in_month (year month:nat) : days:nat{28 <= days /\ days <= 31} =
  if month = 2 then
    if year % 4 = 0 && (year % 100 <> 0 || year % 400 = 0) then 29 else 28
  else if month = 4 || month = 6 || month = 9 || month = 11 then 30
  else 31

type utc_time = {
  year: y:nat{1950 <= y /\ y <= 9999};
  month: m:nat{1 <= m /\ m <= 12};
  day: d:nat{1 <= d /\ d <= days_in_month year month};
  hour: h:nat{h < 24};
  minute: m:nat{m < 60};
  second: s:nat{s < 60};
}

private let two_digits (wire:Frame.transcript) (start:nat{start + 2 <= S.length wire})
  : GTot (option (value:nat{value < 100})) =
  let tens = U8.v (S.index wire start) in
  let ones = U8.v (S.index wire (start + 1)) in
  if 48 <= tens && tens <= 57 && 48 <= ones && ones <= 57 then
    Some ((tens - 48) * 10 + ones - 48)
  else None

private let read_time_fields (wire:Frame.transcript) (start:nat)
    (year:nat{1950 <= year /\ year <= 9999}) : GTot (option utc_time) =
  if S.length wire <> start + 11 || S.index wire (start + 10) <> 0x5auy then None
  else
    match two_digits wire start, two_digits wire (start + 2), two_digits wire (start + 4),
          two_digits wire (start + 6), two_digits wire (start + 8) with
    | Some month, Some day, Some hour, Some minute, Some second ->
        if 1 <= month && month <= 12 && 1 <= day && day <= days_in_month year month &&
          hour < 24 && minute < 60 && second < 60 then
          Some { year; month; day; hour; minute; second }
        else None
    | _, _, _, _, _ -> None

private let decode_time (tag:U8.t) (value:Frame.transcript) : GTot (option utc_time) =
  if tag = 0x17uy && S.length value = 13 then
    match two_digits value 0 with
    | None -> None
    | Some yy -> read_time_fields value 2 (if yy < 50 then 2000 + yy else 1900 + yy)
  else if tag = 0x18uy && S.length value = 15 then
    match two_digits value 0, two_digits value 2 with
    | Some century, Some yy ->
        let year = century * 100 + yy in
        if year < 2050 then None else read_time_fields value 4 year
    | _, _ -> None
  else None

private let take_time (wire:Frame.transcript) : GTot (option (utc_time & Frame.transcript)) =
  if S.length wire = 0 then None else
  let tag = S.index wire 0 in
  if tag <> 0x17uy && tag <> 0x18uy then None else
  match TLV.take_tlv wire tag with
  | None -> None
  | Some (value, rest) ->
      match decode_time tag value with
      | None -> None
      | Some time -> Some (time, rest)

type validity_interval = {
  not_before: utc_time;
  not_after: utc_time;
}

noextract let read_validity (tbs:Frame.transcript) : GTot (option validity_interval) =
  match Leaf.tbs_validity tbs with
  | None -> None
  | Some validity ->
      match take_time validity with
      | None -> None
      | Some (not_before, rest) ->
          match take_time rest with
          | None -> None
          | Some (not_after, tail) ->
              if S.length tail = 0 then Some { not_before; not_after } else None

private let chronological_rank (stamp:utc_time) : nat =
  stamp.year * 10000000000 + stamp.month * 100000000 + stamp.day * 1000000 +
  stamp.hour * 10000 + stamp.minute * 100 + stamp.second

noextract let calendar_at_most (left right:utc_time) : prop =
  left.year < right.year \/ (left.year == right.year /\
    (left.month < right.month \/ (left.month == right.month /\
      (left.day < right.day \/ (left.day == right.day /\
        (left.hour < right.hour \/ (left.hour == right.hour /\
          (left.minute < right.minute \/ (left.minute == right.minute /\
            left.second <= right.second)))))))))

private let chronological_rank_orders_time (left right:utc_time)
  : Lemma (chronological_rank left <= chronological_rank right <==> calendar_at_most left right) = ()

noextract let includes_time (interval:validity_interval) (now:utc_time) : bool =
  chronological_rank interval.not_before <= chronological_rank now &&
  chronological_rank now <= chronological_rank interval.not_after

let includes_time_exact (interval:validity_interval) (now:utc_time)
  : Lemma (includes_time interval now <==>
      calendar_at_most interval.not_before now /\ calendar_at_most now interval.not_after) =
  chronological_rank_orders_time interval.not_before now;
  chronological_rank_orders_time now interval.not_after

noextract let certificate_current (entry:Leaf.certificate_entry) (now:utc_time) : GTot bool =
  match Signature.read_signed_certificate entry.Leaf.certificate with
  | None -> false
  | Some signed ->
      match read_validity signed.Signature.tbs_contents with
      | None -> false
      | Some interval -> includes_time interval now

noextract let rec path_current (path:list Leaf.certificate_entry) (now:utc_time)
  : GTot bool (decreases path) =
  match path with
  | [] -> true
  | entry :: remaining -> certificate_current entry now && path_current remaining now

private let rec current_path_member (path:list Leaf.certificate_entry)
    (index:nat{index < List.Tot.length path}) (now:utc_time)
  : Lemma
      (requires path_current path now)
      (ensures certificate_current (List.Tot.index path index) now)
      (decreases path) =
  match path with
  | [] -> ()
  | _ :: remaining ->
      if index > 0 then current_path_member remaining (index - 1) now

let current_path_member_validity (path:list Leaf.certificate_entry)
    (index:nat{index < List.Tot.length path}) (now:utc_time)
  : Lemma
      (requires path_current path now)
      (ensures exists (signed:Signature.signed_certificate) (interval:validity_interval).
        Signature.reads_signed_certificate (List.Tot.index path index).Leaf.certificate signed /\
        read_validity signed.Signature.tbs_contents == Some interval /\
        calendar_at_most interval.not_before now /\ calendar_at_most now interval.not_after) =
  current_path_member path index now;
  let entry = List.Tot.index path index in
  match Signature.read_signed_certificate entry.Leaf.certificate with
  | None -> ()
  | Some signed ->
      match read_validity signed.Signature.tbs_contents with
      | None -> ()
      | Some interval ->
          includes_time_exact interval now;
          let matches candidate dates =
            Signature.reads_signed_certificate entry.Leaf.certificate candidate /\
            read_validity candidate.Signature.tbs_contents == Some dates /\
            calendar_at_most dates.not_before now /\ calendar_at_most now dates.not_after in
          FStar.Classical.exists_intro (matches signed) interval;
          FStar.Classical.exists_intro (fun candidate -> exists dates. matches candidate dates) signed

noextract let check_current_path_signatures (entries:Frame.transcript) (anchor:Peer.public_point) (now:utc_time)
  : GTot (option (path:list Leaf.certificate_entry{
      Leaf.read_certificate_list entries == Some path /\ path_current path now} &
      Signature.path_signatures anchor path)) =
  match Signature.check_received_path_signatures entries anchor with
  | None -> None
  | Some (| path, signatures |) ->
      if path_current path now then Some (| path, signatures |) else None
