module Tls.PeerFinished

module S = FStar.Seq
module U8 = FStar.UInt8
module Spec = Tls.Spec
open Tls.Util
open FStar.Mul

#set-options "--fuel 1 --ifuel 1 --z3rlimit 350 --split_queries always"

type transcript = b:Spec.bytes{S.length b <= 20480}
type secret = b:Spec.bytes{S.length b = 32}

noextract let frame_at (wire:Spec.bytes) (start stop:nat) (kind:U8.t) : prop =
  start + 4 <= stop /\ stop <= S.length wire /\
  S.index wire start == kind /\ read_be24 wire (start + 1) == stop - start - 4

noextract let next_message (wire:transcript) (start:nat{start <= S.length wire}) (kind:U8.t)
  : GTot (option (stop:nat{start + 4 <= stop /\ stop <= S.length wire})) =
  if start + 4 > S.length wire || S.index wire start <> kind then None
  else
    let stop = start + 4 + read_be24 wire (start + 1) in
    if stop <= S.length wire then Some stop else None

let message_boundary (wire:transcript) (start:nat{start <= S.length wire}) (stop:nat{start + 4 <= stop /\ stop <= S.length wire}) (kind:U8.t)
  : Lemma (next_message wire start kind == Some stop <==> frame_at wire start stop kind) =
  ()

noextract let server_finished_matches (shs:secret) (wire:transcript) (after_hello:nat) : prop =
  exists (extensions cert cv:nat).
    frame_at wire after_hello extensions 8uy /\
    frame_at wire extensions cert 11uy /\
    frame_at wire cert cv 15uy /\
    cv + 36 == S.length wire /\
    S.slice wire cv (S.length wire) ==
      Spec.finished_message (Spec.finished_verify shs (Spec.sha256 (S.slice wire 0 cv)))

noextract let check_server_finished (shs:secret) (wire:transcript)
    (after_hello:nat{after_hello <= S.length wire}) : GTot bool =
  match next_message wire after_hello 8uy with
  | None -> false
  | Some extensions ->
      match next_message wire extensions 11uy with
      | None -> false
      | Some cert ->
          match next_message wire cert 15uy with
          | None -> false
          | Some cv ->
              if cv + 36 <> S.length wire then false
              else
                let before = S.slice wire 0 cv in
                let expected = Spec.finished_message (Spec.finished_verify shs (Spec.sha256 before)) in
                S.eq (S.slice wire cv (S.length wire)) expected

private let sound (shs:secret) (wire:transcript) (after_hello:nat{after_hello <= S.length wire})
  : Lemma (requires check_server_finished shs wire after_hello)
          (ensures server_finished_matches shs wire after_hello) =
  match next_message wire after_hello 8uy with
  | None -> ()
  | Some extensions ->
      match next_message wire extensions 11uy with
      | None -> ()
      | Some cert ->
          match next_message wire cert 15uy with
          | None -> ()
          | Some cv ->
              message_boundary wire after_hello extensions 8uy;
              message_boundary wire extensions cert 11uy;
              message_boundary wire cert cv 15uy;
              let matches (a b c:nat) =
                frame_at wire after_hello a 8uy /\ frame_at wire a b 11uy /\ frame_at wire b c 15uy /\
                c + 36 == S.length wire /\
                S.slice wire c (S.length wire) ==
                  Spec.finished_message (Spec.finished_verify shs (Spec.sha256 (S.slice wire 0 c))) in
              FStar.Classical.exists_intro (matches extensions cert) cv;
              FStar.Classical.exists_intro (fun b -> exists c. matches extensions b c) cert;
              FStar.Classical.exists_intro (fun a -> exists b c. matches a b c) extensions

let check_server_finished_exact (shs:secret) (wire:transcript)
    (after_hello:nat{after_hello <= S.length wire})
  : Lemma (check_server_finished shs wire after_hello <==> server_finished_matches shs wire after_hello) =
  let checking () : Lemma
    (requires server_finished_matches shs wire after_hello)
    (ensures check_server_finished shs wire after_hello) =
    let matches (a b c:nat) =
      frame_at wire after_hello a 8uy /\ frame_at wire a b 11uy /\ frame_at wire b c 15uy /\
      c + 36 == S.length wire /\
      S.slice wire c (S.length wire) ==
        Spec.finished_message (Spec.finished_verify shs (Spec.sha256 (S.slice wire 0 c))) in
    let goal = check_server_finished shs wire after_hello in
    FStar.Classical.exists_elim goal #nat #(fun a -> exists b c. matches a b c) () (fun a ->
      FStar.Classical.exists_elim goal #nat #(fun b -> exists c. matches a b c) () (fun b ->
        FStar.Classical.exists_elim goal #nat #(matches a b) () (fun c ->
          message_boundary wire after_hello a 8uy;
          message_boundary wire a b 11uy;
          message_boundary wire b c 15uy))) in
  FStar.Classical.move_requires checking ();
  let forward () : Lemma (requires check_server_finished shs wire after_hello)
    (ensures server_finished_matches shs wire after_hello) = sound shs wire after_hello in
  FStar.Classical.move_requires forward ()

private let serialized_frame (wire:transcript) (start:nat) (len:nat{len < 16777216})
    (kind:U8.t) (message:Spec.bytes)
  : Lemma
      (requires start + 4 + len <= S.length wire /\ S.length message == 4 + len /\
        S.slice wire start (start + 4 + len) == message /\
        S.slice message 0 4 == Spec.handshake_header kind len)
      (ensures frame_at wire start (start + 4 + len) kind) =
  let header = Spec.handshake_header kind len in
  Tls.Flight.split_serialized header (S.create 1 kind) (Spec.u24_be len);
  S.slice_slice wire start (start + 4 + len) 0 4;
  S.slice_slice wire start (start + 4) 1 4;
  S.lemma_index_slice wire start (start + 4) 0;
  S.lemma_index_slice wire (start + 1) (start + 4) 0;
  S.lemma_index_slice wire (start + 1) (start + 4) 1;
  S.lemma_index_slice wire (start + 1) (start + 4) 2;
  Tls.ByteSequence.encoded_u24 len

private let extensions_header (alpn:bool)
  : Lemma (let m = Spec.encrypted_extensions alpn in
           S.slice m 0 4 == Spec.handshake_header 8uy (S.length m - 4)) =
  let m = Spec.encrypted_extensions alpn in
  reveal_opaque (`%Spec.encrypted_extensions) m;
  let list_size = Spec.u16_be (if alpn then 15 else 0) in
  let hdr = Spec.handshake_header 8uy (if alpn then 17 else 2) in
  if alpn then begin
    let rest1 = S.append list_size (Spec.u16_be 16) in
    let rest2 = S.append rest1 (Spec.u16_be 11) in
    let rest3 = S.append rest2 (Spec.u16_be 9) in
    let rest4 = S.append rest3 (S.create 1 8uy) in
    let name = Spec.lit_bytes "http/1.1" in
    S.append_assoc hdr list_size (Spec.u16_be 16);
    S.append_assoc hdr rest1 (Spec.u16_be 11);
    S.append_assoc hdr rest2 (Spec.u16_be 9);
    S.append_assoc hdr rest3 (S.create 1 8uy);
    S.append_assoc hdr rest4 name;
    Tls.Flight.split_serialized m hdr (S.append rest4 name)
  end else Tls.Flight.split_serialized m hdr list_size

private let certificate_header (chain:Spec.bytes{S.length chain <= 12000})
  : Lemma (let m = Spec.certificate_message chain in
           S.slice m 0 4 == Spec.handshake_header 11uy (S.length m - 4)) =
  let m = Spec.certificate_message chain in
  reveal_opaque (`%Spec.certificate_message) m;
  let hdr = Spec.handshake_header 11uy (4 + S.length chain) in
  let context = S.create 1 0uy in
  let size = Spec.u24_be (S.length chain) in
  S.append_assoc hdr context size;
  S.append_assoc hdr (S.append context size) chain;
  Tls.Flight.split_serialized m hdr (S.append (S.append context size) chain)

private let certificate_verify_header (signature:Spec.bytes{S.length signature <= 74})
  : Lemma (let m = Spec.certificate_verify_message signature in
           S.slice m 0 4 == Spec.handshake_header 15uy (S.length m - 4)) =
  let m = Spec.certificate_verify_message signature in
  reveal_opaque (`%Spec.certificate_verify_message) m;
  let hdr = Spec.handshake_header 15uy (4 + S.length signature) in
  let scheme = Spec.u16_be 1027 in
  let size = Spec.u16_be (S.length signature) in
  S.append_assoc hdr scheme size;
  S.append_assoc hdr (S.append scheme size) signature;
  Tls.Flight.split_serialized m hdr (S.append (S.append scheme size) signature)

#push-options "--z3rlimit 500"
let verifies_emitted_finished (hello:transcript) (secret:secret) (alpn:bool)
    (chain:Spec.bytes{S.length chain <= 12000})
    (signature:Spec.bytes{0 < S.length signature /\ S.length signature <= 74})
  : Lemma
      (requires S.length (S.append hello (Spec.server_flight hello secret alpn chain signature)) <= 20480)
      (ensures (
        let transcript = S.append hello (Spec.server_flight hello secret alpn chain signature) in
        let after_extensions = S.append hello (Spec.encrypted_extensions alpn) in
        let before_cv = S.append after_extensions (Spec.certificate_message chain) in
        let cv = Spec.certificate_verify_message signature in
        let stop = S.length before_cv + S.length cv in
        stop <= S.length transcript /\
        check_server_finished secret transcript (S.length hello) /\
        next_message transcript (S.length hello) 8uy == Some (S.length after_extensions) /\
        next_message transcript (S.length after_extensions) 11uy == Some (S.length before_cv) /\
        next_message transcript (S.length before_cv) 15uy == Some stop /\
        S.slice transcript 0 (S.length before_cv) == before_cv /\
        S.slice transcript (S.length before_cv) stop == cv)) =
  let extensions = Spec.encrypted_extensions alpn in
  let cert = Spec.certificate_message chain in
  let cv = Spec.certificate_verify_message signature in
  let with_extensions = S.append hello extensions in
  let with_cert = S.append with_extensions cert in
  let before_finished = S.append with_cert cv in
  let flight = Spec.server_flight hello secret alpn chain signature in
  let transcript = S.append hello flight in
  let prefix = Spec.server_flight_prefix alpn chain signature in
  let finished = Spec.finished_message (Spec.finished_verify secret (Spec.sha256 before_finished)) in
  reveal_opaque (`%Spec.server_flight) flight;
  S.append_assoc hello extensions cert;
  S.append_assoc hello (S.append extensions cert) cv;
  S.append_assoc hello prefix finished;
  Tls.Flight.split_serialized transcript before_finished finished;
  Tls.Flight.split_serialized before_finished with_cert cv;
  Tls.Flight.split_serialized with_cert with_extensions cert;
  Tls.Flight.split_serialized with_extensions hello extensions;
  let a = S.length hello in
  let b = S.length with_extensions in
  let c = S.length with_cert in
  let d = S.length before_finished in
  S.slice_slice transcript 0 d c d;
  S.slice_slice transcript 0 d 0 c;
  S.slice_slice transcript 0 c b c;
  S.slice_slice transcript 0 c 0 b;
  S.slice_slice transcript 0 b a b;
  extensions_header alpn;
  certificate_header chain;
  certificate_verify_header signature;
  serialized_frame transcript a (S.length extensions - 4) 8uy extensions;
  serialized_frame transcript b (S.length cert - 4) 11uy cert;
  serialized_frame transcript c (S.length cv - 4) 15uy cv;
  message_boundary transcript a b 8uy;
  message_boundary transcript b c 11uy;
  message_boundary transcript c d 15uy;
  assert (check_server_finished secret transcript a)
#pop-options
