module Tls.Server
(* TLS 1.3 server (RFC 8446): TLS_CHACHA20_POLY1305_SHA256, x25519, ecdsa_secp256r1_sha256,
   no resumption / 0-RTT / client auth / HelloRetryRequest / KeyUpdate.
   One TLS record is processed per [input] call.
   Proven (Low-star): memory safety, no overflow, buffer disjointness discipline.
   NOT proved: protocol correctness (tested by interoperability). *)
open FStar.HyperStack.ST
module B = LowStar.Buffer
module MB = LowStar.Monotonic.Buffer
module IB = LowStar.ImmutableBuffer
module U32 = FStar.UInt32
module U8 = FStar.UInt8
module HS = FStar.HyperStack
open FStar.Mul
open Tls.Util
open Tls.Crypto
open Tls.State
open Tls.Kdf
open Tls.Flight
module H = Tls.Hello
module Ch = Tls.ChValid
module S = FStar.Seq
module Spec = Tls.Spec

#set-options "--z3rlimit 300 --fuel 1 --ifuel 1"

(* Each listener policy admits one group. A hybrid-required listener does
   not select the classical share even when the client supplies both. *)
noextract let accepts_hello_for_group (b:Spec.bytes) (aes hybrid:bool) : prop =
  Ch.valid_body b /\ H.client_suite b aes <> 0 /\
  (let offers = H.client_extensions b in
   offers.tls13 /\ offers.p256_sha256 /\
   (if hybrid then offers.hybrid_group /\ offers.hybrid_share <> 0 /\
       offers.hybrid_share + 1216 <= S.length b
    else offers.x25519 <> 0 /\ offers.x25519 + 32 <= S.length b) /\
   (offers.alpn_present ==> offers.http11))

noextract let accepts_client_hello (b:Spec.bytes) (aes:bool) : prop =
  accepts_hello_for_group b aes false

(* ---- ClientHello validation: returns 0 if acceptable, else a TLS alert description ---- *)
val check_ch : chb:H.body -> bl:U32.t{U32.v bl = B.length chb} -> pr:H.resb -> aesok:bool -> hybrid:bool
  -> Stack U32.t
     (requires fun h -> B.live h chb /\ B.live h pr /\ B.disjoint chb pr)
     (ensures fun h0 r h1 -> B.modifies (B.loc_buffer pr) h0 h1 /\
        (U32.v r = 0 <==> accepts_hello_for_group (B.as_seq h0 chb) aesok hybrid) /\
        (B.get h1 pr 0 == 1ul ==>
          U32.v (B.get h1 pr 6) == H.client_suite (B.as_seq h0 chb) aesok /\
          H.read_extensions h1 pr == H.client_extensions (B.as_seq h0 chb)) /\
        (U32.v r = 0 ==>
          Ch.valid_body (B.as_seq h0 chb) /\ B.get h1 pr 0 == 1ul /\ B.get h1 pr 6 <> 0ul /\
          U32.v bl >= 35 /\ B.get h1 pr 1 == 35ul /\
          U32.v (B.get h1 pr 2) == U8.v (B.get h0 chb 34) /\
          U32.v (B.get h1 pr 2) <= 32 /\ U32.v (B.get h1 pr 1) + U32.v (B.get h1 pr 2) <= U32.v bl /\
          (if hybrid then U32.v (B.get h1 pr 11) + 1216 <= U32.v bl
           else U32.v (B.get h1 pr 3) + 32 <= U32.v bl)))
#push-options "--split_queries always"
let check_ch chb bl pr aesok hybrid =
  let h0 = get () in
  H.parse chb bl pr;
  let parsed = get () in
  reveal_opaque (`%Ch.valid_body) (Ch.valid_body (B.as_seq h0 chb));
  let ok = B.index pr 0ul in
  let so = B.index pr 1ul in
  let sl = B.index pr 2ul in
  let ks = B.index pr (if hybrid then 11ul else 3ul) in
  let share_len = if hybrid then 1216ul else 32ul in
  let hybrid_group = B.index pr 12ul in
  let group_offered = not hybrid || hybrid_group = 1ul in
  let alpn = B.index pr 4ul in
  let alp = B.index pr 5ul in
  let cc0 = B.index pr 6ul in
  let sv = B.index pr 7ul in
  let sg = B.index pr 8ul in
  let offers_chacha = B.index pr 9ul in
  (* AES-128-GCM only if this CPU supports it; otherwise fall back to ChaCha20 if the client offers it *)
  let cc = if cc0 = 1ul && not aesok then (if offers_chacha = 1ul then 3ul else 0ul) else cc0 in
  H.select_enabled_suite (B.as_seq h0 chb) aesok;
  B.upd pr 6ul cc;
  let selected = get () in
  assert (H.read_extensions selected pr == H.read_extensions parsed pr);
  assert (ok = 1ul ==> U32.v sl <= 32 /\ U32.v so + U32.v sl <= U32.v bl);
  if ok <> 1ul then 50ul
  else if sv <> 1ul then 70ul
  else if cc = 0ul || sg <> 1ul || not group_offered || ks = 0ul then 40ul
  else if alp = 1ul && alpn <> 1ul then 120ul
  else if U32.gt sl 32ul || U32.gt so bl || U32.gt sl (U32.sub bl so) || U32.gt ks bl || U32.gt share_len (U32.sub bl ks)
  then 50ul
  else 0ul
#pop-options

val emit_sh : out:ibuf{B.length out = 20480} -> sh:ibuf
  -> shl:U32.t{U32.v shl <= B.length sh /\ U32.v shl <= 1210} -> ccs:bool
  -> Stack U32.t
     (requires fun h -> B.live h out /\ B.live h sh /\ B.disjoint out sh)
     (ensures fun h0 r h1 -> B.modifies (B.loc_buffer out) h0 h1 /\ U32.v r = 5 + U32.v shl + (if ccs then 6 else 0) /\
       S.slice (B.as_seq h1 out) 0 (U32.v r) ==
         Spec.server_hello_records (S.slice (B.as_seq h0 sh) 0 (U32.v shl)) ccs)
#push-options "--split_queries always"
let emit_sh out sh shl ccs =
  let h0 = get () in
  empty_prefix (B.as_seq h0 out);
  S.append_empty_l (S.create 1 22uy);
  reveal_opaque (`%Spec.server_hello_records) (Spec.server_hello_records (S.slice (B.as_seq h0 sh) 0 (U32.v shl)) ccs);
  let o = append_u8 out 0ul 22uy in
  let o = append_u16 out o 771ul in
  let o = append_u16 out o shl in
  let shm = B.sub sh 0ul shl in
  let o = append_buf out o shm shl in
  if ccs then begin
    let o = append_u8 out o 20uy in
    let o = append_u16 out o 771ul in
    let o = append_u16 out o 1ul in
    append_u8 out o 1uy
  end else o
#pop-options

noextract let ephemeral_scalar (rnd:Spec.bytes{S.length rnd = 96}) : key:Spec.bytes{S.length key = 32} =
  S.slice rnd 32 64

noextract let selected_peer_share (b:Spec.bytes) : GTot (option (key:Spec.bytes{S.length key = 32})) =
  let pos = (H.client_extensions b).x25519 in
  if pos <> 0 && pos + 32 <= S.length b then Some (S.slice b pos (pos + 32)) else None

noextract let server_hello_ready (b:Spec.bytes) (aes:bool) (rnd:Spec.bytes{S.length rnd = 96}) : prop =
  accepts_client_hello b aes /\
  (match selected_peer_share b with
   | None -> False
   | Some peer -> ~ (Spec.x25519_shared (ephemeral_scalar rnd) peer == Spec.zeros32))

val ecdh_part : epub:ibuf{B.length epub = 32} -> shared:ibuf{B.length shared = 32} -> rnd:ibuf{B.length rnd = 96}
  -> peer:ibuf{B.length peer = 32}
  -> Stack bool
     (requires fun h -> B.live h epub /\ B.live h shared /\ B.live h rnd /\ B.live h peer /\ B.disjoint epub shared /\ B.disjoint epub rnd /\ B.disjoint epub peer /\ B.disjoint shared rnd /\ B.disjoint shared peer /\ B.disjoint rnd peer)
     (ensures fun h0 ok h1 -> B.modifies (B.loc_union (B.loc_buffer epub) (B.loc_buffer shared)) h0 h1 /\
       (let scalar = ephemeral_scalar (B.as_seq h0 rnd) in
        B.as_seq h1 epub == Spec.x25519_public scalar /\
        B.as_seq h1 shared == Spec.x25519_shared scalar (B.as_seq h0 peer) /\
        (ok <==> ~ (B.as_seq h1 shared == Spec.zeros32))))
#push-options "--split_queries always"
let ecdh_part epub shared rnd peer =
  let h0 = get () in
  push_frame ();
  let epriv = B.alloca 0uy 32ul in
  B.blit rnd 32ul epriv 0ul 32ul;
  let before = get () in
  S.lemma_eq_intro (B.as_seq before epriv) (ephemeral_scalar (B.as_seq h0 rnd));
  Hacl.Curve25519_51.secret_to_public epub epriv;
  let r = Hacl.Curve25519_51.ecdh shared epriv peer in
  pop_frame ();
  r
#pop-options

noextract let flight_result (before after:state_bytes)
    (incoming:Spec.bytes{S.length incoming <= 20480}) (messages:Spec.bytes{S.length messages <= 20480})
    (alpn:bool) (chain:Spec.bytes{S.length chain <= 12000})
    (key:Spec.bytes{S.length key = 32}) (rnd:Spec.bytes{S.length rnd = 96})
    (plain:Spec.bytes{S.length plain <= 12300}) (wire:Spec.bytes) : prop =
  let suite = S.index before (U32.v o_suite) in
  let th = Spec.sha256 messages in
  let ms = S.slice before 72 104 in
  Spec.matches_server_flight incoming (S.slice before 40 72) alpn chain key rnd plain /\
  messages == S.append incoming plain /\
  wire == Spec.sealed_record suite (S.slice before 188 220) (S.slice before 220 232)
    (S.slice before 232 240) 22uy plain /\
  S.index after (U32.v o_phase) == 1uy /\ S.index after (U32.v o_suite) == suite /\
  S.slice after 8 104 == S.slice before 8 104 /\
  S.slice after 136 188 == S.slice before 136 188 /\
  S.slice after 104 136 == th /\
  S.slice after 248 280 == Spec.derive_secret ms (Spec.lit_bytes "c ap traffic") th /\
  keys_installed after 188 220 232 suite (Spec.derive_secret ms (Spec.lit_bytes "s ap traffic") th)

[@@"opaque_to_smt"]
noextract let completed_flight (before after:state_bytes)
    (incoming:Spec.bytes{S.length incoming <= 20480}) (messages:Spec.bytes{S.length messages <= 20480})
    (alpn:bool) (chain:Spec.bytes{S.length chain <= 12000})
    (key:Spec.bytes{S.length key = 32}) (rnd:Spec.bytes{S.length rnd = 96}) (wire:Spec.bytes) : prop =
  exists (plain:Spec.bytes{S.length plain <= 12300}).
    flight_result before after incoming messages alpn chain key rnd plain wire

let certify_flight (before after:state_bytes)
    (incoming:Spec.bytes{S.length incoming <= 20480}) (messages:Spec.bytes{S.length messages <= 20480})
    (alpn:bool) (chain:Spec.bytes{S.length chain <= 12000})
    (key:Spec.bytes{S.length key = 32}) (rnd:Spec.bytes{S.length rnd = 96})
    (plain:Spec.bytes{S.length plain <= 12300}) (wire:Spec.bytes)
  : Lemma (requires flight_result before after incoming messages alpn chain key rnd plain wire)
          (ensures completed_flight before after incoming messages alpn chain key rnd wire) =
  FStar.Classical.exists_intro (fun p -> flight_result before after incoming messages alpn chain key rnd p wire) plain;
  reveal_opaque (`%completed_flight) (completed_flight before after incoming messages alpn chain key rnd wire)

let flight_preserves_traffic_state (before after:state_bytes)
  : Lemma (requires flight_state_preserved before after)
          (ensures S.slice before 72 104 == S.slice after 72 104 /\
                   S.slice before 188 220 == S.slice after 188 220 /\
                   S.slice before 220 232 == S.slice after 220 232 /\
                   S.slice before 232 240 == S.slice after 232 240 /\
                   S.index before 245 == S.index after 245) =
  S.lemma_eq_intro (S.slice before 72 104) (S.slice after 72 104);
  S.lemma_eq_intro (S.slice before 188 220) (S.slice after 188 220);
  S.lemma_eq_intro (S.slice before 220 232) (S.slice after 220 232);
  S.lemma_eq_intro (S.slice before 232 240) (S.slice after 232 240)

(* Protect the exact flight added to the transcript before installing application keys. *)
val flight_part :
     st:stb -> tr:trb -> chain:ibuf -> clen:U32.t{U32.v clen = B.length chain /\ U32.v clen <= 12000}
  -> pkey:ibuf{B.length pkey = 32} -> rnd:ibuf{B.length rnd = 96} -> alpn:bool
  -> out:ibuf{B.length out = 20480} -> pos:U32.t{U32.v pos <= 1221}
  -> Stack U32.t
     (requires fun h -> B.live h st /\ B.live h tr /\ B.live h chain /\ B.live h pkey /\ B.live h rnd /\ B.live h out /\ B.disjoint st tr /\ B.disjoint st chain /\ B.disjoint st pkey /\ B.disjoint st rnd /\ B.disjoint st out /\ B.disjoint tr chain /\ B.disjoint tr pkey /\ B.disjoint tr rnd /\ B.disjoint tr out /\ B.disjoint chain pkey /\ B.disjoint chain rnd /\ B.disjoint chain out /\ B.disjoint pkey rnd /\ B.disjoint pkey out /\ B.disjoint rnd out)
     (ensures fun h0 r h1 -> B.modifies (B.loc_union (B.loc_union (B.loc_buffer st) (B.loc_buffer tr)) (B.loc_buffer out)) h0 h1 /\
        (U32.v r == 0 ==> phase_at h1 st == phase_at h0 st) /\
        U32.v r <= 20480 /\
        (write_record_ready (B.as_seq h0 st) /\
          plaintext_flight_ready (B.as_seq h0 st) (transcript h0 st tr) alpn
            (B.as_seq h0 chain) (B.as_seq h0 pkey) (B.as_seq h0 rnd) ==> U32.v r <> 0) /\
        (U32.v r <> 0 ==> U32.v pos <= U32.v r /\ phase_at h1 st == 1uy /\
          S.slice (B.as_seq h1 out) 0 (U32.v pos) == S.slice (B.as_seq h0 out) 0 (U32.v pos) /\
          completed_flight (B.as_seq h0 st) (B.as_seq h1 st) (transcript h0 st tr) (transcript h1 st tr)
            alpn (B.as_seq h0 chain) (B.as_seq h0 pkey) (B.as_seq h0 rnd) (S.slice (B.as_seq h1 out) (U32.v pos) (U32.v r))))
#push-options "--split_queries always --z3rlimit 400"
let flight_part st tr chain clen pkey rnd alpn out pos =
  let h0 = get () in
  push_frame ();
  let fl = B.alloca 0uy 14000ul in
  let fllen = build_flight st tr chain clen pkey rnd alpn fl in
  let res =
    if fllen = 0ul then 0ul
    else begin
      let fb = B.sub fl 0ul fllen in
      let rb = B.sub out pos (U32.add fllen 22ul) in
      let built = get () in
      flight_preserves_traffic_state (B.as_seq h0 st) (B.as_seq built st);
      assert (write_record_ready (B.as_seq built st) <==> write_record_ready (B.as_seq h0 st));
      let n = send_rec st 22uy fb fllen rb in
      if n = 0ul then 0ul
      else begin
        let sent = get () in
        B.loc_buffer_mgsub_eq (B.trivial_preorder U8.t) out pos (U32.add fllen 22ul);
        B.loc_disjoint_loc_buffer_from_to out 0ul pos pos (U32.add pos n);
        B.modifies_buffer_from_to_elim out 0ul pos
          (B.loc_union (B.loc_buffer rb) (B.loc_buffer st)) built sent;
        preserved_state_slice (B.as_seq built st) (B.as_seq sent st) 232 240 72 104;
        preserved_state_slice (B.as_seq built st) (B.as_seq sent st) 232 240 104 136;
        app_secret st true;
        let client_app = get () in
        preserved_state_slice (B.as_seq sent st) (B.as_seq client_app st) 248 280 72 104;
        preserved_state_slice (B.as_seq sent st) (B.as_seq client_app st) 248 280 104 136;
        app_secret st false;
        let server_app = get () in
        B.upd st o_phase 1uy;
        let done_flight = get () in
        preserve_installed_keys (B.as_seq server_app st) (B.as_seq done_flight st) 0 1 188 220 232
          (B.get client_app st 245)
          (Spec.derive_secret (state_slice client_app st 72 32) (Spec.lit_bytes "s ap traffic")
            (state_slice client_app st 104 32));
        S.lemma_eq_intro (S.slice (B.as_seq h0 st) 8 104) (S.slice (B.as_seq done_flight st) 8 104);
        S.lemma_eq_intro (S.slice (B.as_seq h0 st) 136 188) (S.slice (B.as_seq done_flight st) 136 188);
        S.lemma_eq_intro (S.slice (B.as_seq built st) 104 136) (S.slice (B.as_seq done_flight st) 104 136);
        S.lemma_eq_intro (S.slice (B.as_seq client_app st) 248 280) (S.slice (B.as_seq done_flight st) 248 280);
        assert (transcript done_flight st tr == transcript built st tr);
        assert (B.get done_flight st 245 == B.get h0 st 245 /\ B.get client_app st 245 == B.get h0 st 245);
        assert (B.as_seq sent rb == S.slice (B.as_seq sent rb) 0 (U32.v n));
        assert (S.slice (B.as_seq done_flight out) (U32.v pos) (U32.v pos + U32.v n) == B.as_seq sent rb);
        certify_flight (B.as_seq h0 st) (B.as_seq done_flight st) (transcript h0 st tr) (transcript done_flight st tr)
          alpn (B.as_seq h0 chain) (B.as_seq h0 pkey) (B.as_seq h0 rnd) (B.as_seq built fb) (B.as_seq sent rb);
        U32.add pos n
      end
    end in
  let h_end = get () in
  pop_frame ();
  let h_return = get () in
  assert (B.as_seq h_return st == B.as_seq h_end st /\
    transcript h_return st tr == transcript h_end st tr /\ B.as_seq h_return out == B.as_seq h_end out);
  res
#pop-options

(* record negotiated parameters: cipher suite into the connection state, ALPN flag for the caller *)
val note_hello : st:stb -> ad:B.buffer U8.t{B.length ad = 2} -> suite:U32.t -> alpn:U32.t
  -> Stack unit (requires fun h -> B.live h st /\ B.live h ad /\ B.disjoint st ad)
     (ensures fun h0 _ h1 -> B.modifies (B.loc_union (B.loc_buffer st) (B.loc_buffer ad)) h0 h1 /\
        phase_at h1 st == phase_at h0 st /\
        B.get h1 st (U32.v o_suite) == FStar.Int.Cast.uint32_to_uint8 suite /\
        B.get h1 st (U32.v o_aesok) == B.get h0 st (U32.v o_aesok) /\
        B.get h1 ad 1 == (if alpn = 1ul then 1uy else 0uy))
let note_hello st ad suite alpn =
  B.upd st o_suite (FStar.Int.Cast.uint32_to_uint8 suite);
  B.upd ad 1ul (if alpn = 1ul then 1uy else 0uy)

(* The ClientHello transcript includes its four-byte handshake header. *)
noextract let hello_negotiation (client:Spec.bytes) (aes alpn:bool) (sid:Spec.bytes) (suite:nat) : prop =
  4 <= S.length client /\
  (let b = S.slice client 4 (S.length client) in
   accepts_client_hello b aes /\ 35 <= S.length b /\
   (let len = U8.v (S.index b 34) in
    35 + len <= S.length b /\ sid == S.slice b 35 (35 + len) /\
    suite == H.client_suite b aes /\ alpn == (H.client_extensions b).http11))

noextract let hello_key_exchange (client:Spec.bytes) (rnd:Spec.bytes{S.length rnd = 96})
    (public_share shared_secret:Spec.bytes) : prop =
  4 <= S.length client /\
  (match selected_peer_share (S.slice client 4 (S.length client)) with
   | None -> False
   | Some peer ->
       let scalar = ephemeral_scalar rnd in
       public_share == Spec.x25519_public scalar /\
       shared_secret == Spec.x25519_shared scalar peer /\ ~ (shared_secret == Spec.zeros32))

type hello_material = {
  session_id: (x:Spec.bytes{S.length x <= 32});
  cipher_suite: (x:nat{x < 65536});
  public_share: (x:Spec.bytes{S.length x = 32});
  shared_secret: (x:Spec.bytes{S.length x = 32});
}

noextract let hello_matches (state:Spec.bytes{S.length state = 512}) (aes alpn:bool)
  (client:Spec.bytes{S.length client <= 4100}) (rnd:Spec.bytes{S.length rnd = 96})
  (messages:Spec.bytes{S.length messages <= 20480}) (wire:Spec.bytes) (m:hello_material) : prop =
  let server = Spec.server_hello (S.slice rnd 0 32) m.session_id m.cipher_suite m.public_share in
  let suite = U8.v (S.index state (U32.v o_suite)) in
  hello_negotiation client aes alpn m.session_id suite /\ m.cipher_suite == 4864 + suite /\
  hello_key_exchange client rnd m.public_share m.shared_secret /\
  messages == S.append client server /\
  wire == Spec.server_hello_records server (S.length m.session_id > 0) /\
  handshake_schedule state m.shared_secret messages

noextract let modeled_hello_transcript (client:Spec.bytes{4 <= S.length client /\ S.length client <= 4100})
    (aes:bool) (rnd:Spec.bytes{S.length rnd = 96})
    : GTot (option (messages:Spec.bytes{0 < S.length messages /\ S.length messages <= 4222})) =
  let b = S.slice client 4 (S.length client) in
  if S.length b < 35 then None
  else
    let len = U8.v (S.index b 34) in
    if len > 32 || S.length b < 35 + len then None
    else
      let sid = S.slice b 35 (35 + len) in
      let server = Spec.server_hello (S.slice rnd 0 32) sid (4864 + H.client_suite b aes)
        (Spec.x25519_public (ephemeral_scalar rnd)) in
      Some (S.append client server)

noextract let server_flight_ready (client:Spec.bytes{4 <= S.length client /\ S.length client <= 4100})
    (aes:bool) (chain:Spec.bytes{S.length chain <= 12000}) (key:Spec.bytes{S.length key = 32})
    (rnd:Spec.bytes{S.length rnd = 96}) : prop =
  let b = S.slice client 4 (S.length client) in
  server_hello_ready b aes rnd /\
  (H.client_suite b aes = 1 ==> EverCrypt.AEAD.aes128gcm_available ()) /\
  (match modeled_hello_transcript client aes rnd with
   | None -> False
   | Some messages -> Some? (Spec.flight_signature messages (H.client_extensions b).http11 chain key rnd))

[@@"opaque_to_smt"]
noextract let established_hello (state:Spec.bytes{S.length state = 512}) (aes alpn:bool)
  (client:Spec.bytes{S.length client <= 4100}) (rnd:Spec.bytes{S.length rnd = 96})
  (messages:Spec.bytes{S.length messages <= 20480}) (wire:Spec.bytes) : prop =
  exists (m:hello_material). hello_matches state aes alpn client rnd messages wire m

private let ready_after_hello (state:state_bytes) (aes alpn:bool)
    (client:Spec.bytes{4 <= S.length client /\ S.length client <= 4100})
    (rnd:Spec.bytes{S.length rnd = 96}) (messages:Spec.bytes{S.length messages <= 20480})
    (chain:Spec.bytes{S.length chain <= 12000}) (key:Spec.bytes{S.length key = 32}) (wire:Spec.bytes)
  : Lemma
      (requires established_hello state aes alpn client rnd messages wire /\
        stored_trlen state == S.length messages /\ server_flight_ready client aes chain key rnd)
      (ensures write_record_ready state /\ plaintext_flight_ready state messages alpn chain key rnd) =
  reveal_opaque (`%established_hello) (established_hello state aes alpn client rnd messages wire);
  FStar.Classical.exists_elim (write_record_ready state /\ plaintext_flight_ready state messages alpn chain key rnd)
    #(hello_material) #(hello_matches state aes alpn client rnd messages wire) ()
    (fun m ->
      assert (modeled_hello_transcript client aes rnd == Some messages);
      reveal_opaque (`%handshake_schedule) (handshake_schedule state m.shared_secret messages);
      ())

let certify_hello (state:Spec.bytes{S.length state = 512}) (aes alpn:bool)
  (client:Spec.bytes{S.length client <= 4100}) (rnd:Spec.bytes{S.length rnd = 96})
  (messages:Spec.bytes{S.length messages <= 20480}) (wire:Spec.bytes) (m:hello_material)
  : Lemma (requires hello_matches state aes alpn client rnd messages wire m)
          (ensures established_hello state aes alpn client rnd messages wire) =
  FStar.Classical.exists_intro (hello_matches state aes alpn client rnd messages wire) m;
  reveal_opaque (`%established_hello) (established_hello state aes alpn client rnd messages wire)

(* Record the two hello messages, install handshake keys and emit ServerHello. *)
#push-options "--split_queries always"
let emit_hello_with_schedule (st:stb) (tr:trb) (out:ibuf{B.length out = 20480})
    (random:ibuf{B.length random = 96}) (client:ibuf) (len:U32.t{U32.v len = B.length client /\ U32.v len <= 4100})
    (sid:ibuf) (sid_len:U32.t{U32.v sid_len = B.length sid /\ U32.v sid_len <= 32})
    (share:ibuf) (share_len:U32.t{U32.v share_len = B.length share /\ (share_len == 32ul \/ share_len == 1120ul)})
    (shared:ibuf) (secret_len:U32.t{U32.v secret_len = B.length shared /\ (secret_len == 32ul \/ secret_len == 64ul)})
    (group:U32.t{U32.v group < 65536}) (suite:U32.t{suite == 1ul \/ suite == 3ul})
  : Stack U32.t
      (requires fun h -> B.live h st /\ B.live h tr /\ B.live h out /\ B.live h random /\
        B.live h client /\ B.live h sid /\ B.live h share /\ B.live h shared /\
        B.disjoint st tr /\ B.disjoint st out /\ B.disjoint st random /\ B.disjoint st client /\
        B.disjoint st sid /\ B.disjoint st share /\ B.disjoint st shared /\ B.disjoint tr out /\
        B.disjoint tr random /\ B.disjoint tr client /\ B.disjoint tr sid /\ B.disjoint tr share /\
        B.disjoint tr shared /\ B.disjoint out random /\ B.disjoint out client /\ B.disjoint out sid /\
        B.disjoint out share /\ B.disjoint out shared /\ B.disjoint random sid /\ B.disjoint random share /\
        B.disjoint sid share /\ U8.v (B.get h st (U32.v o_suite)) == U32.v suite)
      (ensures fun h0 pos h1 ->
        B.modifies (B.loc_union (B.loc_union (B.loc_buffer st) (B.loc_buffer tr)) (B.loc_buffer out)) h0 h1 /\
        phase_at h1 st == phase_at h0 st /\ U8.v (B.get h1 st (U32.v o_suite)) == U32.v suite /\
        stored_trlen (B.as_seq h1 st) == S.length (transcript h1 st tr) /\
        (let message = Spec.server_hello_for_group (S.slice (B.as_seq h0 random) 0 32) (B.as_seq h0 sid)
            (4864 + U32.v suite) (U32.v group) (B.as_seq h0 share) in
         let plain = Spec.server_hello_records message (U32.v sid_len > 0) in
         let both = S.append (B.as_seq h0 client) message in
         U32.v pos == S.length plain /\ U32.v pos <= 1221 /\
         S.slice (B.as_seq h1 out) 0 (U32.v pos) == plain /\
         transcript h1 st tr == both /\ handshake_schedule (B.as_seq h1 st) (B.as_seq h0 shared) both)) =
  let initial = get () in
  push_frame ();
  let capacity = U32.add 90ul share_len in
  let hello = B.alloca 0uy capacity in
  let hello_len = build_sh hello random sid sid_len share share_len (U32.add 4864ul suite) group in
  let hello_message = B.sub hello 0ul hello_len in
  let built = get () in
  assert (B.as_seq built hello_message ==
    Spec.server_hello_for_group (S.slice (B.as_seq initial random) 0 32) (B.as_seq initial sid)
      (4864 + U32.v suite) (U32.v group) (B.as_seq initial share));
  set_trlen st 0ul;
  let reset = get () in
  empty_prefix (B.as_seq reset tr);
  S.append_empty_l (B.as_seq initial client);
  let first = tr_add st tr client len in
  let added_client = get () in
  assert (first /\ transcript added_client st tr == B.as_seq initial client);
  let second = tr_add st tr hello_message hello_len in
  let added_hello = get () in
  assert (second /\ transcript added_hello st tr == S.append (B.as_seq initial client) (B.as_seq built hello_message));
  assert (phase_at added_hello st == phase_at initial st /\ U8.v (B.get added_hello st (U32.v o_suite)) == U32.v suite);
  key_sched st tr shared secret_len;
  let keyed = get () in
  assert (stored_trlen (B.as_seq keyed st) == S.length (transcript keyed st tr));
  let pos = emit_sh out hello hello_len (U32.gt sid_len 0ul) in
  let sent = get () in
  assert (B.as_seq sent st == B.as_seq keyed st /\ transcript sent st tr == transcript keyed st tr);
  pop_frame ();
  let after = get () in
  assert (B.as_seq after st == B.as_seq keyed st /\ transcript after st tr == transcript keyed st tr /\ B.as_seq after out == B.as_seq sent out);
  pos
#pop-options

(* Append both hello messages, derive secrets, and emit the same ServerHello. *)
private inline_for_extraction
val complete_hello : st:stb -> tr:trb -> out:ibuf{B.length out = 20480} -> ad:B.buffer U8.t{B.length ad = 2}
  -> rnd:ibuf{B.length rnd = 96} -> chm:ibuf -> rlen:U32.t{U32.v rlen = B.length chm /\ U32.v rlen <= 4100}
  -> sidb:ibuf -> sl:U32.t{U32.v sl = B.length sidb /\ U32.v sl <= 32}
  -> epub:ibuf{B.length epub = 32} -> shared:ibuf{B.length shared = 32} -> suite:U32.t
  -> Stack U32.t
     (requires fun h ->
       B.live h st /\ B.live h tr /\ B.live h out /\ B.live h ad /\ B.live h rnd /\
       B.live h chm /\ B.live h sidb /\ B.live h epub /\ B.live h shared /\
       B.disjoint st tr /\ B.disjoint st out /\ B.disjoint st ad /\ B.disjoint st rnd /\
       B.disjoint st chm /\ B.disjoint st sidb /\ B.disjoint st epub /\ B.disjoint st shared /\
       B.disjoint tr out /\ B.disjoint tr ad /\ B.disjoint tr rnd /\ B.disjoint tr chm /\
       B.disjoint tr sidb /\ B.disjoint tr epub /\ B.disjoint tr shared /\
       B.disjoint out ad /\ B.disjoint out rnd /\ B.disjoint out chm /\ B.disjoint out sidb /\
       B.disjoint out epub /\ B.disjoint out shared /\ B.disjoint ad rnd /\ B.disjoint ad chm /\
       B.disjoint ad sidb /\ B.disjoint ad epub /\ B.disjoint ad shared /\ B.disjoint rnd sidb /\
       B.disjoint rnd epub /\ B.disjoint sidb epub /\
       U8.v (B.get h st (U32.v o_suite)) == U32.v suite /\
       hello_negotiation (B.as_seq h chm) (B.get h st (U32.v o_aesok) = 1uy) (B.get h ad 1 = 1uy)
         (B.as_seq h sidb) (U32.v suite) /\
       hello_key_exchange (B.as_seq h chm) (B.as_seq h rnd) (B.as_seq h epub) (B.as_seq h shared))
     (ensures fun h0 r h1 ->
       B.modifies (B.loc_union (B.loc_union (B.loc_buffer st) (B.loc_buffer tr))
         (B.loc_union (B.loc_buffer out) (B.loc_buffer ad))) h0 h1 /\
       U32.v r == 95 + U32.v sl + (if U32.v sl = 0 then 0 else 6) /\
       phase_at h1 st == phase_at h0 st /\
       B.get h1 ad 1 == B.get h0 ad 1 /\
       stored_trlen (B.as_seq h1 st) == S.length (transcript h1 st tr) /\
       established_hello (B.as_seq h1 st) (B.get h0 st (U32.v o_aesok) = 1uy)
         (B.get h1 ad 1 = 1uy) (B.as_seq h0 chm)
         (B.as_seq h0 rnd) (transcript h1 st tr) (S.slice (B.as_seq h1 out) 0 (U32.v r)))
#push-options "--split_queries always"
let complete_hello st tr out ad rnd chm rlen sidb sl epub shared suite =
  let h0 = get () in
  assert (suite == 1ul \/ suite == 3ul);
  let pos = emit_hello_with_schedule st tr out rnd chm rlen sidb sl epub 32ul shared 32ul 29ul suite in
  let h_end = get () in
  reveal_opaque (`%Spec.server_hello)
    (Spec.server_hello (S.slice (B.as_seq h0 rnd) 0 32) (B.as_seq h0 sidb)
      (4864 + U32.v suite) (B.as_seq h0 epub));
  certify_hello (B.as_seq h_end st) (B.get h0 st (U32.v o_aesok) = 1uy) (B.get h0 ad 1 = 1uy)
    (B.as_seq h0 chm) (B.as_seq h0 rnd)
    (transcript h_end st tr) (S.slice (B.as_seq h_end out) 0 (U32.v pos))
    { session_id = B.as_seq h0 sidb; cipher_suite = 4864 + U32.v suite;
      public_share = B.as_seq h0 epub; shared_secret = B.as_seq h0 shared };
  pos
#pop-options

(* ClientHello -> (transcript, ServerHello, handshake keys, ServerHello record in out).
   Returns bytes written to out (>0), or 0 with ad[0] = alert description. ad[1] = ALPN http/1.1 flag. *)
val hello_part :
     st:stb -> tr:trb -> rnd:ibuf{B.length rnd = 96}
  -> inp:ibuf -> rlen:U32.t{U32.v rlen >= 4 /\ U32.v rlen <= 4100 /\ 5 + U32.v rlen <= B.length inp}
  -> out:ibuf{B.length out = 20480} -> ad:B.buffer U8.t{B.length ad = 2}
  -> Stack U32.t
     (requires fun h -> B.live h st /\ B.live h tr /\ B.live h rnd /\ B.live h inp /\ B.live h out /\ B.live h ad /\ B.disjoint st tr /\ B.disjoint st rnd /\ B.disjoint st inp /\ B.disjoint st out /\ B.disjoint st ad /\ B.disjoint tr rnd /\ B.disjoint tr inp /\ B.disjoint tr out /\ B.disjoint tr ad /\ B.disjoint rnd inp /\ B.disjoint rnd out /\ B.disjoint rnd ad /\ B.disjoint inp out /\ B.disjoint inp ad /\ B.disjoint out ad)
     (ensures fun h0 r h1 -> B.modifies (B.loc_union (B.loc_union (B.loc_buffer st) (B.loc_buffer tr))
                                (B.loc_union (B.loc_buffer out) (B.loc_buffer ad))) h0 h1 /\ U32.v r <= 171 /\
       phase_at h1 st == phase_at h0 st /\
       (U32.v r <> 0 <==> server_hello_ready (S.slice (B.as_seq h0 inp) 9 (5 + U32.v rlen))
         (B.get h0 st (U32.v o_aesok) = 1uy) (B.as_seq h0 rnd)) /\
       (U32.v r <> 0 ==> stored_trlen (B.as_seq h1 st) == S.length (transcript h1 st tr) /\
         established_hello (B.as_seq h1 st) (B.get h0 st (U32.v o_aesok) = 1uy) (B.get h1 ad 1 = 1uy)
         (S.slice (B.as_seq h0 inp) 5 (5 + U32.v rlen)) (B.as_seq h0 rnd)
         (transcript h1 st tr) (S.slice (B.as_seq h1 out) 0 (U32.v r))))
#push-options "--z3rlimit 1000 --split_queries always"
let hello_part st tr rnd inp rlen out ad =
  let h0 = get () in
  push_frame ();
  let pr = B.alloca 0ul 13ul in
  let bl = U32.sub rlen 4ul in
  let chb = B.sub inp 9ul bl in
  let aesb = B.index st o_aesok in
  let code = check_ch chb bl pr (aesb = 1uy) false in
  let res =
    if code <> 0ul then (B.upd ad 0ul (FStar.Int.Cast.uint32_to_uint8 code); 0ul)
    else begin
      let so = B.index pr 1ul in
      let sl = B.index pr 2ul in
      let ks = B.index pr 3ul in
      let alpn = B.index pr 4ul in
      let suite = B.index pr 6ul in
      note_hello st ad suite alpn;
      let epub = B.alloca 0uy 32ul in
      let shared = B.alloca 0uy 32ul in
      let peer = B.sub chb ks 32ul in
      let before_exchange = get () in
      assert (selected_peer_share (B.as_seq before_exchange chb) == Some (B.as_seq before_exchange peer));
      let okdh = ecdh_part epub shared rnd peer in
      if not okdh then (B.upd ad 0ul 47uy; 0ul)
      else begin
        let chm = B.sub inp 5ul rlen in
        let sidb = B.sub chb so sl in
        let before = get () in
        S.slice_slice (B.as_seq h0 inp) 5 (5 + U32.v rlen) 4 (U32.v rlen);
        assert (B.as_seq before chm == S.slice (B.as_seq h0 inp) 5 (5 + U32.v rlen) /\
          B.as_seq before rnd == B.as_seq h0 rnd /\
          B.get before st (U32.v o_aesok) == B.get h0 st (U32.v o_aesok));
        assert (hello_negotiation (B.as_seq before chm) (aesb = 1uy) (B.get before ad 1 = 1uy)
          (B.as_seq before sidb) (U32.v suite));
        assert (hello_key_exchange (B.as_seq before chm) (B.as_seq before rnd)
          (B.as_seq before epub) (B.as_seq before shared));
        complete_hello st tr out ad rnd chm rlen sidb sl epub shared suite
      end
    end in
  let h_end = get () in
  pop_frame ();
  let h_return = get () in
  assert (B.as_seq h_return st == B.as_seq h_end st /\
    transcript h_return st tr == transcript h_end st tr /\ B.as_seq h_return out == B.as_seq h_end out);
  res
#pop-options

type hello_checkpoint = {
  hello_state: state_bytes;
  hello_messages: (m:Spec.bytes{S.length m <= 20480});
  hello_wire: Spec.bytes;
  protected_wire: Spec.bytes;
}

noextract let handshake_matches (after:state_bytes) (aes:bool) (client:Spec.bytes{S.length client <= 4100})
    (rnd:Spec.bytes{S.length rnd = 96}) (messages:Spec.bytes{S.length messages <= 20480}) (alpn:bool)
    (chain:Spec.bytes{S.length chain <= 12000}) (key:Spec.bytes{S.length key = 32})
    (wire:Spec.bytes) (hello:hello_checkpoint) : prop =
  established_hello hello.hello_state aes alpn client rnd hello.hello_messages hello.hello_wire /\
  completed_flight hello.hello_state after hello.hello_messages messages alpn chain key rnd hello.protected_wire /\
  wire == S.append hello.hello_wire hello.protected_wire

[@@"opaque_to_smt"]
noextract let established_handshake (after:state_bytes) (aes:bool) (client:Spec.bytes{S.length client <= 4100})
    (rnd:Spec.bytes{S.length rnd = 96}) (messages:Spec.bytes{S.length messages <= 20480}) (alpn:bool)
    (chain:Spec.bytes{S.length chain <= 12000}) (key:Spec.bytes{S.length key = 32}) (wire:Spec.bytes) : prop =
  exists (hello:hello_checkpoint). handshake_matches after aes client rnd messages alpn chain key wire hello

let certify_handshake (after:state_bytes) (aes:bool) (client:Spec.bytes{S.length client <= 4100})
    (rnd:Spec.bytes{S.length rnd = 96}) (messages:Spec.bytes{S.length messages <= 20480}) (alpn:bool)
    (chain:Spec.bytes{S.length chain <= 12000}) (key:Spec.bytes{S.length key = 32})
    (wire:Spec.bytes) (hello:hello_checkpoint)
  : Lemma (requires handshake_matches after aes client rnd messages alpn chain key wire hello)
          (ensures established_handshake after aes client rnd messages alpn chain key wire) =
  FStar.Classical.exists_intro (handshake_matches after aes client rnd messages alpn chain key wire) hello;
  reveal_opaque (`%established_handshake) (established_handshake after aes client rnd messages alpn chain key wire)

val do_ch :
     st:stb -> tr:trb -> chain:ibuf -> clen:U32.t{U32.v clen = B.length chain /\ U32.v clen <= 12000}
  -> pkey:ibuf{B.length pkey = 32} -> rnd:ibuf{B.length rnd = 96}
  -> inp:ibuf -> rlen:U32.t{U32.v rlen >= 4 /\ U32.v rlen <= 4100 /\ 5 + U32.v rlen <= B.length inp}
  -> out:ibuf{B.length out = 20480} -> ad:B.buffer U8.t{B.length ad = 2}
  -> Stack U32.t
     (requires fun h -> B.live h st /\ B.live h tr /\ B.live h chain /\ B.live h pkey /\ B.live h rnd /\ B.live h inp /\ B.live h out /\ B.live h ad /\ B.disjoint st tr /\ B.disjoint st chain /\ B.disjoint st pkey /\ B.disjoint st rnd /\ B.disjoint st inp /\ B.disjoint st out /\ B.disjoint st ad /\ B.disjoint tr chain /\ B.disjoint tr pkey /\ B.disjoint tr rnd /\ B.disjoint tr inp /\ B.disjoint tr out /\ B.disjoint tr ad /\ B.disjoint chain pkey /\ B.disjoint chain rnd /\ B.disjoint chain inp /\ B.disjoint chain out /\ B.disjoint chain ad /\ B.disjoint pkey rnd /\ B.disjoint pkey inp /\ B.disjoint pkey out /\ B.disjoint pkey ad /\ B.disjoint rnd inp /\ B.disjoint rnd out /\ B.disjoint rnd ad /\ B.disjoint inp out /\ B.disjoint inp ad /\ B.disjoint out ad)
     (ensures fun h0 r h1 -> B.modifies (B.loc_union (B.loc_union (B.loc_buffer st) (B.loc_buffer tr))
                                (B.loc_union (B.loc_buffer out) (B.loc_buffer ad))) h0 h1 /\ U32.v r <= 20480 /\
       (U32.v r == 0 ==> phase_at h1 st == phase_at h0 st) /\
       (server_flight_ready (S.slice (B.as_seq h0 inp) 5 (5 + U32.v rlen))
         (B.get h0 st (U32.v o_aesok) = 1uy) (B.as_seq h0 chain) (B.as_seq h0 pkey) (B.as_seq h0 rnd) ==>
         U32.v r <> 0) /\
       (U32.v r <> 0 ==> phase_at h1 st == 1uy /\ established_handshake (B.as_seq h1 st) (B.get h0 st (U32.v o_aesok) = 1uy)
         (S.slice (B.as_seq h0 inp) 5 (5 + U32.v rlen)) (B.as_seq h0 rnd)
         (transcript h1 st tr) (B.get h1 ad 1 = 1uy) (B.as_seq h0 chain) (B.as_seq h0 pkey) (S.slice (B.as_seq h1 out) 0 (U32.v r))))
#push-options "--split_queries always --z3rlimit 400"
let do_ch st tr chain clen pkey rnd inp rlen out ad =
  let h0 = get () in
  S.slice_slice (B.as_seq h0 inp) 5 (5 + U32.v rlen) 4 (U32.v rlen);
  let pos = hello_part st tr rnd inp rlen out ad in
  if pos = 0ul then 0ul
  else begin
    let a = B.index ad 1ul in
    let hello = get () in
    let when_ready () : Lemma
        (requires server_flight_ready (S.slice (B.as_seq h0 inp) 5 (5 + U32.v rlen)) (B.get h0 st (U32.v o_aesok) = 1uy)
          (B.as_seq h0 chain) (B.as_seq h0 pkey) (B.as_seq h0 rnd))
        (ensures write_record_ready (B.as_seq hello st) /\
          plaintext_flight_ready (B.as_seq hello st) (transcript hello st tr) (a = 1uy)
            (B.as_seq hello chain) (B.as_seq hello pkey) (B.as_seq hello rnd)) =
      ready_after_hello (B.as_seq hello st) (B.get h0 st (U32.v o_aesok) = 1uy) (a = 1uy)
        (S.slice (B.as_seq h0 inp) 5 (5 + U32.v rlen)) (B.as_seq h0 rnd) (transcript hello st tr) (B.as_seq h0 chain) (B.as_seq h0 pkey)
        (S.slice (B.as_seq hello out) 0 (U32.v pos)) in
    FStar.Classical.move_requires when_ready ();
    let n = flight_part st tr chain clen pkey rnd (a = 1uy) out pos in
    if n = 0ul then (B.upd ad 0ul 80uy; 0ul)
    else begin
      let h1 = get () in
      extend (B.as_seq h1 out) (U32.v pos) (U32.v n - U32.v pos)
        (S.slice (B.as_seq hello out) 0 (U32.v pos)) (S.slice (B.as_seq h1 out) (U32.v pos) (U32.v n));
      certify_handshake (B.as_seq h1 st) (B.get h0 st (U32.v o_aesok) = 1uy)
        (S.slice (B.as_seq h0 inp) 5 (5 + U32.v rlen))
        (B.as_seq h0 rnd) (transcript h1 st tr) (a = 1uy) (B.as_seq h0 chain) (B.as_seq h0 pkey)
        (S.slice (B.as_seq h1 out) 0 (U32.v n))
        { hello_state = B.as_seq hello st; hello_messages = transcript hello st tr;
          hello_wire = S.slice (B.as_seq hello out) 0 (U32.v pos);
          protected_wire = S.slice (B.as_seq h1 out) (U32.v pos) (U32.v n) };
      n
    end
  end
#pop-options

let established_handshake_selects_suite (state:state_bytes) (aes alpn:bool)
    (client:Spec.bytes{S.length client <= 4100}) (rnd:Spec.bytes{S.length rnd = 96})
    (messages:Spec.bytes{S.length messages <= 20480})
    (chain:Spec.bytes{S.length chain <= 12000}) (key:Spec.bytes{S.length key = 32}) (wire:Spec.bytes)
  : Lemma
      (requires established_handshake state aes client rnd messages alpn chain key wire)
      (ensures 4 <= S.length client /\
        (let suite = S.index state (U32.v o_suite) in
         U8.v suite == H.client_suite (S.slice client 4 (S.length client)) aes /\
         (suite == 1uy \/ suite == 3uy) /\ (suite == 1uy ==> aes))) =
  let conclusion = 4 <= S.length client /\
    (let suite = S.index state (U32.v o_suite) in
     U8.v suite == H.client_suite (S.slice client 4 (S.length client)) aes /\
     (suite == 1uy \/ suite == 3uy) /\ (suite == 1uy ==> aes)) in
  reveal_opaque (`%established_handshake) (established_handshake state aes client rnd messages alpn chain key wire);
  FStar.Classical.exists_elim conclusion #hello_checkpoint
    #(handshake_matches state aes client rnd messages alpn chain key wire) () (fun hello ->
      let initial = hello.hello_state in
      let transcript = hello.hello_messages in
      reveal_opaque (`%established_hello)
        (established_hello initial aes alpn client rnd transcript hello.hello_wire);
      reveal_opaque (`%completed_flight)
        (completed_flight initial state transcript messages alpn chain key rnd hello.protected_wire);
      FStar.Classical.exists_elim conclusion #hello_material
        #(hello_matches initial aes alpn client rnd transcript hello.hello_wire) () (fun _ ->
          H.select_enabled_suite (S.slice client 4 (S.length client)) aes;
          FStar.Classical.exists_elim conclusion #(plain:Spec.bytes{S.length plain <= 12300})
            #(fun p -> flight_result initial state transcript messages alpn chain key rnd p hello.protected_wire)
            () (fun _ -> ())))
