module Tls.CertificateDer

module S = FStar.Seq
module U8 = FStar.UInt8
module Frame = Tls.PeerFinished
open Tls.Util

#set-options "--fuel 1 --ifuel 1 --z3rlimit 180 --split_queries always"

private let finish_tlv (wire:Frame.transcript) (header len:nat)
  : GTot (option (Frame.transcript & Frame.transcript)) =
  if header + len <= S.length wire then
    Some (S.slice wire header (header + len), S.slice wire (header + len) (S.length wire))
  else None

noextract let take_tlv (wire:Frame.transcript) (tag:U8.t)
  : GTot (option (Frame.transcript & Frame.transcript)) =
  if S.length wire < 2 || S.index wire 0 <> tag then None
  else
    let first = U8.v (S.index wire 1) in
    if first < 128 then finish_tlv wire 2 first
    else if first = 129 && 3 <= S.length wire then
      let n = U8.v (S.index wire 2) in
      if n < 128 then None else finish_tlv wire 3 n
    else if first = 130 && 4 <= S.length wire then
      let hi = U8.v (S.index wire 2) in
      if hi = 0 then None else finish_tlv wire 4 (read_be16 wire 2)
    else None

noextract let canonical_header (wire:Frame.transcript) (tag:U8.t) (header len:nat) : prop =
  2 <= S.length wire /\ S.index wire 0 == tag /\
  (let first = U8.v (S.index wire 1) in
    (header == 2 /\ first < 128 /\ len == first) \/
    (header == 3 /\ first == 129 /\ 3 <= S.length wire /\
      128 <= U8.v (S.index wire 2) /\ len == U8.v (S.index wire 2)) \/
    (header == 4 /\ first == 130 /\ 4 <= S.length wire /\
      0 < U8.v (S.index wire 2) /\ len == read_be16 wire 2))

noextract let has_tlv_prefix (wire:Frame.transcript) (tag:U8.t) (header len:nat)
    (value rest:Frame.transcript) : prop =
  canonical_header wire tag header len /\ header + len <= S.length wire /\
  value == S.slice wire header (header + len) /\
  rest == S.slice wire (header + len) (S.length wire)

let take_tlv_exact (wire:Frame.transcript) (tag:U8.t) (value rest:Frame.transcript)
  : Lemma (take_tlv wire tag == Some (value, rest) <==>
    (exists (header len:nat). has_tlv_prefix wire tag header len value rest)) =
  let matches header len = has_tlv_prefix wire tag header len value rest in
  let parses = take_tlv wire tag == Some (value, rest) in
  let accepted () : Lemma (requires parses) (ensures exists (header len:nat). matches header len) =
    if S.length wire >= 2 && S.index wire 0 = tag then begin
      let first = U8.v (S.index wire 1) in
      if first < 128 then begin
        FStar.Classical.exists_intro (matches 2) first;
        FStar.Classical.exists_intro (fun header -> exists len. matches header len) 2
      end else if first = 129 && 3 <= S.length wire then begin
        let len = U8.v (S.index wire 2) in
        FStar.Classical.exists_intro (matches 3) len;
        FStar.Classical.exists_intro (fun header -> exists len. matches header len) 3
      end else if first = 130 && 4 <= S.length wire then begin
        let len = read_be16 wire 2 in
        FStar.Classical.exists_intro (matches 4) len;
        FStar.Classical.exists_intro (fun header -> exists len. matches header len) 4
      end
    end in
  let complete () : Lemma (requires exists (header len:nat). matches header len) (ensures parses) =
    FStar.Classical.exists_elim parses #nat #(fun header -> exists len. matches header len) () (fun header ->
      FStar.Classical.exists_elim parses #nat #(matches header) () (fun len ->
        assert (take_tlv wire tag == finish_tlv wire header len))) in
  FStar.Classical.move_requires accepted ();
  FStar.Classical.move_requires complete ()

(* Signing covers the header as well as the value. Recover that span from
   the same parse that selects the value and the unconsumed suffix. *)
noextract let take_encoded_tlv (wire:Frame.transcript) (tag:U8.t)
  : GTot (result:option (Frame.transcript & Frame.transcript & Frame.transcript){
      match result with
      | None -> take_tlv wire tag == None
      | Some (encoded, value, rest) ->
          take_tlv wire tag == Some (value, rest) /\
          S.length rest <= S.length wire /\
          encoded == S.slice wire 0 (S.length wire - S.length rest)}) =
  match take_tlv wire tag with
  | None -> None
  | Some (value, rest) ->
      take_tlv_exact wire tag value rest;
      let bounded header len : Lemma
          (requires has_tlv_prefix wire tag header len value rest)
          (ensures S.length rest <= S.length wire) = () in
      FStar.Classical.exists_elim (S.length rest <= S.length wire)
        #nat #(fun header -> exists len. has_tlv_prefix wire tag header len value rest)
        () (fun header ->
          FStar.Classical.exists_elim (S.length rest <= S.length wire)
            #nat #(fun len -> has_tlv_prefix wire tag header len value rest)
            () (fun len -> bounded header len));
      Some (S.slice wire 0 (S.length wire - S.length rest), value, rest)
