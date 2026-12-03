module Tls.PqcServer

open FStar.HyperStack.ST
module B = LowStar.Buffer
module HS = FStar.HyperStack
module S = FStar.Seq
module U8 = FStar.UInt8
module U32 = FStar.UInt32
module Spec = Tls.Spec
module Hybrid = Tls.PqcHybrid
module KEM = Rust.MlKem768
module Server = Tls.Server
module Hello = Tls.Hello
module Kdf = Tls.Kdf
open Tls.Util
open Tls.State

#set-options "--fuel 1 --ifuel 1 --z3rlimit 300 --split_queries always"

(* The existing 96 random bytes retain their layout. Encapsulation uses the
   following 32 bytes, independent of the X25519 scalar and signing nonce. *)
noextract let hybrid_exchange (client:Hybrid.bytes 1216) (random:Hybrid.bytes 128)
    (server_share:Hybrid.bytes 1120) (shared:Hybrid.bytes 64) : prop =
  let key = S.slice client 0 1184 in
  let peer = S.slice client 1184 1216 in
  let scalar = Server.ephemeral_scalar (S.slice random 0 96) in
  let x25519_secret = Spec.x25519_shared scalar peer in
  if KEM.valid_key key then
    let ciphertext, mlkem_secret = KEM.encapsulation key (S.slice random 96 128) in
    ~ (x25519_secret == Spec.zeros32) /\
    server_share == Hybrid.server_share ciphertext (Spec.x25519_public scalar) /\
    shared == Hybrid.combined_secret mlkem_secret x25519_secret
  else False

let derive_exchange (client:ibuf{B.length client = 1216}) (random:ibuf{B.length random = 128})
    (share:ibuf{B.length share = 1120}) (shared:ibuf{B.length shared = 64})
  : Stack bool
      (requires fun h -> B.live h client /\ B.live h random /\ B.live h share /\ B.live h shared /\
        B.disjoint client random /\ B.disjoint client share /\ B.disjoint client shared /\
        B.disjoint random share /\ B.disjoint random shared /\ B.disjoint share shared)
      (ensures fun h0 ok h1 ->
        B.modifies (B.loc_union (B.loc_buffer share) (B.loc_buffer shared)) h0 h1 /\
        (ok <==> hybrid_exchange (B.as_seq h0 client) (B.as_seq h0 random)
          (B.as_seq h1 share) (B.as_seq h1 shared))) =
  let before = get () in
  let peer_x = B.sub client 1184ul 32ul in
  let peer_kem = B.sub client 0ul 1184ul in
  let rnd_x = B.sub random 0ul 96ul in
  let rnd_kem = B.sub random 96ul 32ul in
  let x_share = B.sub share 1088ul 32ul in
  let x_secret = B.sub shared 32ul 32ul in
  let ciphertext = B.sub share 0ul 1088ul in
  let kem_secret = B.sub shared 0ul 32ul in
  let x_ok = Server.ecdh_part x_share x_secret rnd_x peer_x in
  let after_x = get () in
  assert (B.as_seq after_x x_secret ==
    Spec.x25519_shared (Server.ephemeral_scalar (S.slice (B.as_seq before random) 0 96))
      (S.slice (B.as_seq before client) 1184 1216));
  if not x_ok then false
  else begin
    let ok = KEM.encapsulate peer_kem rnd_kem ciphertext kem_secret in
    let after = get () in
    assert (ok == KEM.valid_key (S.slice (B.as_seq before client) 0 1184));
    assert (B.as_seq after x_share == B.as_seq after_x x_share /\ B.as_seq after x_secret == B.as_seq after_x x_secret);
    if ok then begin
      S.lemma_split (B.as_seq after share) 1088;
      S.lemma_split (B.as_seq after shared) 32;
      assert (B.as_seq after share == Hybrid.server_share (B.as_seq after ciphertext) (B.as_seq after x_share));
      assert (B.as_seq after shared == Hybrid.combined_secret (B.as_seq after kem_secret) (B.as_seq after x_secret))
    end;
    ok
  end

noextract let hybrid_negotiation (client:Spec.bytes{4 <= S.length client}) (aes alpn:bool)
    (sid:Spec.bytes) (suite:nat) (key_share:Hybrid.bytes 1216) : prop =
  let body = S.slice client 4 (S.length client) in
  Server.accepts_hello_for_group body aes true /\ 35 <= S.length body /\
  (let len = U8.v (S.index body 34) in
   let offers = Hello.client_extensions body in
   35 + len <= S.length body /\ sid == S.slice body 35 (35 + len) /\
   suite == Hello.client_suite body aes /\ alpn == offers.http11 /\
   offers.hybrid_share + 1216 <= S.length body /\
   key_share == S.slice body offers.hybrid_share (offers.hybrid_share + 1216))

noextract noeq type flight_material = {
  session_id: sid:Spec.bytes{S.length sid <= 32};
  client_share: Hybrid.bytes 1216;
  server_share: Hybrid.bytes 1120;
  shared_secret: Hybrid.bytes 64;
  keyed: state_bytes;
}

noextract let flight_matches (after:state_bytes) (aes alpn:bool)
    (client:Spec.bytes{4 <= S.length client /\ S.length client <= 4100}) (random:Hybrid.bytes 128)
    (chain:Spec.bytes{S.length chain <= 12000}) (key:Hybrid.bytes 32)
    (messages:Spec.bytes{S.length messages <= 20480}) (wire:Spec.bytes) (m:flight_material) : prop =
  let suite = U8.v (S.index m.keyed (U32.v o_suite)) in
  let hello = Spec.server_hello_for_group (S.slice random 0 32) m.session_id (4864 + suite) 4588 m.server_share in
  let plain = Spec.server_hello_records hello (S.length m.session_id > 0) in
  let both = S.append client hello in
  hybrid_negotiation client aes alpn m.session_id suite m.client_share /\
  hybrid_exchange m.client_share random m.server_share m.shared_secret /\
  Kdf.handshake_schedule m.keyed m.shared_secret both /\
  S.length plain <= S.length wire /\ S.slice wire 0 (S.length plain) == plain /\
  Server.completed_flight m.keyed after both messages alpn chain key (S.slice random 0 96)
    (S.slice wire (S.length plain) (S.length wire))

[@@"opaque_to_smt"]
noextract let completed_hybrid_flight (after:state_bytes) (aes:bool)
    (client:Spec.bytes{4 <= S.length client /\ S.length client <= 4100}) (random:Hybrid.bytes 128)
    (chain:Spec.bytes{S.length chain <= 12000}) (key:Hybrid.bytes 32)
    (messages:Spec.bytes{S.length messages <= 20480}) (wire:Spec.bytes) : prop =
  exists (m:flight_material) (alpn:bool). flight_matches after aes alpn client random chain key messages wire m

private noextract let server_message (random:Hybrid.bytes 96) (sid:Spec.bytes{S.length sid <= 32})
    (suite:nat{suite <= 255}) (share:Hybrid.bytes 1120)
  : message:Spec.bytes{S.length message == 1178 + S.length sid} =
  Spec.server_hello_for_group (S.slice random 0 32) sid (4864 + suite) 4588 share

private let certify_flight (after:state_bytes) (aes alpn:bool)
    (client:Spec.bytes{4 <= S.length client /\ S.length client <= 4100}) (random:Hybrid.bytes 128)
    (chain:Spec.bytes{S.length chain <= 12000}) (key:Hybrid.bytes 32)
    (messages:Spec.bytes{S.length messages <= 20480}) (wire:Spec.bytes)
    (m:flight_material) (suite:nat{suite <= 255}) (pos:nat{pos <= S.length wire})
  : Lemma (requires
      U8.v (S.index m.keyed (U32.v o_suite)) == suite /\
      hybrid_negotiation client aes alpn m.session_id suite m.client_share /\
      hybrid_exchange m.client_share random m.server_share m.shared_secret /\
      (let hello = server_message (S.slice random 0 96) m.session_id suite m.server_share in
       let both = S.append client hello in
       let plain = Spec.server_hello_records hello (S.length m.session_id > 0) in
       Kdf.handshake_schedule m.keyed m.shared_secret both /\
       pos == S.length plain /\ S.slice wire 0 pos == plain /\
       Server.completed_flight m.keyed after both messages alpn chain key (S.slice random 0 96)
         (S.slice wire pos (S.length wire))))
    (ensures completed_hybrid_flight after aes client random chain key messages wire) =
  S.slice_slice random 0 96 0 32;
  assert (flight_matches after aes alpn client random chain key messages wire m);
  FStar.Classical.exists_intro (fun a -> flight_matches after aes a client random chain key messages wire m) alpn;
  FStar.Classical.exists_intro (fun material ->
    exists (a:bool). flight_matches after aes a client random chain key messages wire material) m;
  reveal_opaque (`%completed_hybrid_flight) (completed_hybrid_flight after aes client random chain key messages wire)

private let preserve_flight_inputs (random chain key:ibuf) (writes:B.loc) (before after:HS.mem)
  : Lemma (requires B.modifies writes before after /\
      B.live before random /\ B.live before chain /\ B.live before key /\
      B.loc_disjoint (B.loc_buffer random) writes /\ B.loc_disjoint (B.loc_buffer chain) writes /\
      B.loc_disjoint (B.loc_buffer key) writes)
    (ensures B.as_seq after random == B.as_seq before random /\
      B.as_seq after chain == B.as_seq before chain /\ B.as_seq after key == B.as_seq before key) =
  B.modifies_buffer_elim random writes before after;
  B.modifies_buffer_elim chain writes before after;
  B.modifies_buffer_elim key writes before after

private let suite_byte (suite:U32.t{suite == 1ul \/ suite == 3ul})
  : Lemma (U8.v (FStar.Int.Cast.uint32_to_uint8 suite) == U32.v suite) = ()

private noextract let flight_writes (st:stb) (tr:trb) (out ad:ibuf) : B.loc =
  B.loc_union (B.loc_union (B.loc_buffer st) (B.loc_buffer tr))
    (B.loc_union (B.loc_buffer out) (B.loc_buffer ad))

(* The successful exchange supplies the exact inputs to the shared TLS flight.
   This step owns the combined secret through key derivation and erasure. *)
private let send_hybrid_flight (st:stb) (tr:trb) (chain:ibuf) (clen:U32.t{U32.v clen = B.length chain /\ U32.v clen <= 12000})
    (key:ibuf{B.length key = 32}) (random:ibuf{B.length random = 128})
    (client:ibuf) (len:U32.t{U32.v len = B.length client /\ 4 <= U32.v len /\ U32.v len <= 4100})
    (sid:ibuf) (sid_len:U32.t{U32.v sid_len = B.length sid /\ U32.v sid_len <= 32})
    (peer:ibuf{B.length peer = 1216}) (share:ibuf{B.length share = 1120})
    (shared:ibuf{B.length shared = 64}) (suite:U32.t{suite == 1ul \/ suite == 3ul}) (alpn:U32.t)
    (out:ibuf{B.length out = 20480}) (ad:B.buffer U8.t{B.length ad = 2})
  : Stack U32.t
      (requires fun h -> B.live h st /\ B.live h tr /\ B.live h chain /\ B.live h key /\ B.live h random /\
        B.live h client /\ B.live h sid /\ B.live h peer /\ B.live h share /\ B.live h shared /\
        B.live h out /\ B.live h ad /\ B.disjoint st tr /\ B.disjoint st chain /\ B.disjoint st key /\
        B.disjoint st random /\ B.disjoint st client /\ B.disjoint st sid /\ B.disjoint st share /\
        B.disjoint st shared /\ B.disjoint st out /\ B.disjoint st ad /\ B.disjoint tr chain /\
        B.disjoint tr key /\ B.disjoint tr random /\ B.disjoint tr client /\ B.disjoint tr sid /\
        B.disjoint tr share /\ B.disjoint tr shared /\ B.disjoint tr out /\ B.disjoint tr ad /\
        B.disjoint chain key /\ B.disjoint chain random /\ B.disjoint chain shared /\ B.disjoint chain out /\
        B.disjoint chain ad /\ B.disjoint key random /\ B.disjoint key shared /\ B.disjoint key out /\
        B.disjoint key ad /\ B.disjoint random sid /\ B.disjoint random share /\ B.disjoint random shared /\
        B.disjoint random out /\ B.disjoint random ad /\ B.disjoint client out /\ B.disjoint client ad /\
        B.disjoint client shared /\ B.disjoint sid share /\ B.disjoint sid out /\ B.disjoint sid ad /\
        B.disjoint share out /\ B.disjoint share ad /\ B.disjoint shared out /\ B.disjoint shared ad /\
        B.disjoint out ad /\
        hybrid_negotiation (B.as_seq h client) (B.get h st (U32.v o_aesok) = 1uy) (alpn = 1ul)
          (B.as_seq h sid) (U32.v suite) (B.as_seq h peer) /\
        hybrid_exchange (B.as_seq h peer) (B.as_seq h random) (B.as_seq h share) (B.as_seq h shared))
      (ensures fun h0 r h1 -> B.modifies
          (B.loc_union (B.loc_buffer shared) (flight_writes st tr out ad)) h0 h1 /\
        U32.v r <= 20480 /\
        (r == 0ul ==> phase_at h1 st == phase_at h0 st) /\
        (r <> 0ul ==> phase_at h1 st == 1uy /\
          completed_hybrid_flight (B.as_seq h1 st) (B.get h0 st (U32.v o_aesok) = 1uy)
            (B.as_seq h0 client) (B.as_seq h0 random) (B.as_seq h0 chain) (B.as_seq h0 key)
            (transcript h1 st tr) (S.slice (B.as_seq h1 out) 0 (U32.v r)))) =
  let entry = get () in
  let aes = B.index st o_aesok = 1uy in
  let rnd = B.sub random 0ul 96ul in
  B.upd ad 0ul 80uy;
  let flagged = get () in
  Server.note_hello st ad suite alpn;
  let noted = get () in
  preserve_flight_inputs rnd chain key (B.loc_buffer ad) entry flagged;
  preserve_flight_inputs rnd chain key (B.loc_union (B.loc_buffer st) (B.loc_buffer ad)) flagged noted;
  suite_byte suite;
  assert (U8.v (B.get noted st (U32.v o_suite)) == U32.v suite);
  let pos = Server.emit_hello_with_schedule st tr out rnd client len sid sid_len
    share 1120ul shared 64ul 4588ul suite in
  let used = get () in
  preserve_flight_inputs rnd chain key
    (B.loc_union (B.loc_union (B.loc_buffer st) (B.loc_buffer tr)) (B.loc_buffer out)) noted used;
  KEM.wipe_shared shared;
  let keyed = get () in
  preserve_flight_inputs rnd chain key (B.loc_buffer shared) used keyed;
  assert (B.as_seq keyed st == B.as_seq used st /\ transcript keyed st tr == transcript used st tr /\
    B.as_seq keyed out == B.as_seq used out);
  let written = Server.flight_part st tr chain clen key rnd (alpn = 1ul) out pos in
  if written <> 0ul then begin
    let after = get () in
    S.lemma_len_slice (B.as_seq after tr) 0 (trlen_g (B.as_seq after st));
    S.slice_slice (B.as_seq after out) 0 (U32.v written) 0 (U32.v pos);
    S.slice_slice (B.as_seq after out) 0 (U32.v written) (U32.v pos) (U32.v written);
    certify_flight (B.as_seq after st) aes (alpn = 1ul) (B.as_seq entry client)
      (B.as_seq entry random) (B.as_seq entry chain) (B.as_seq entry key)
      (transcript after st tr) (S.slice (B.as_seq after out) 0 (U32.v written))
      {session_id = B.as_seq entry sid; client_share = B.as_seq entry peer;
       server_share = B.as_seq entry share; shared_secret = B.as_seq entry shared;
       keyed = B.as_seq keyed st} (U32.v suite) (U32.v pos)
  end;
  written

let build_hybrid_flight (st:stb) (tr:trb) (chain:ibuf) (clen:U32.t{U32.v clen = B.length chain /\ U32.v clen <= 12000})
    (key:ibuf{B.length key = 32}) (random:ibuf{B.length random = 128})
    (client:ibuf) (len:U32.t{U32.v len = B.length client /\ 4 <= U32.v len /\ U32.v len <= 4100})
    (out:ibuf{B.length out = 20480}) (ad:B.buffer U8.t{B.length ad = 2})
  : Stack U32.t
      (requires fun h -> B.live h st /\ B.live h tr /\ B.live h chain /\ B.live h key /\ B.live h random /\
        B.live h client /\ B.live h out /\ B.live h ad /\
        B.disjoint st tr /\ B.disjoint st chain /\ B.disjoint st key /\ B.disjoint st random /\
        B.disjoint st client /\ B.disjoint st out /\ B.disjoint st ad /\ B.disjoint tr chain /\
        B.disjoint tr key /\ B.disjoint tr random /\ B.disjoint tr client /\ B.disjoint tr out /\ B.disjoint tr ad /\
        B.disjoint chain key /\ B.disjoint chain random /\ B.disjoint chain out /\ B.disjoint chain ad /\
        B.disjoint key random /\ B.disjoint key out /\ B.disjoint key ad /\ B.disjoint random client /\
        B.disjoint random out /\ B.disjoint random ad /\ B.disjoint client out /\ B.disjoint client ad /\ B.disjoint out ad)
      (ensures fun h0 r h1 -> B.modifies (flight_writes st tr out ad) h0 h1 /\
        U32.v r <= 20480 /\
        (r == 0ul ==> phase_at h1 st == phase_at h0 st) /\
        (r <> 0ul ==> phase_at h1 st == 1uy /\
          completed_hybrid_flight (B.as_seq h1 st) (B.get h0 st (U32.v o_aesok) = 1uy)
            (B.as_seq h0 client) (B.as_seq h0 random) (B.as_seq h0 chain) (B.as_seq h0 key)
            (transcript h1 st tr) (S.slice (B.as_seq h1 out) 0 (U32.v r)))) =
  let entry = get () in
  push_frame ();
  let frame = get () in
  let offered = B.alloca 0ul 13ul in
  let body_len = U32.sub len 4ul in
  let body = B.sub client 4ul body_len in
  let aes = B.index st o_aesok = 1uy in
  let code = Server.check_ch body body_len offered aes true in
  let result =
    if code <> 0ul then begin
      B.upd ad 0ul (FStar.Int.Cast.uint32_to_uint8 code);
      0ul
    end
    else begin
      let sid_len = B.index offered 2ul in
      let offset = B.index offered 11ul in
      let suite = B.index offered 6ul in
      let alpn = B.index offered 4ul in
      let sid = B.sub body 35ul sid_len in
      let peer = B.sub body offset 1216ul in
      let share = B.alloca 0uy 1120ul in
      let shared = B.alloca 0uy 64ul in
      B.upd ad 0ul 47uy;
      let ready = get () in
      assert (hybrid_negotiation (B.as_seq entry client) aes (alpn = 1ul)
        (B.as_seq ready sid) (U32.v suite) (B.as_seq ready peer));
      assert (suite == 1ul \/ suite == 3ul);
      if derive_exchange peer random share shared then begin
        let exchanged = get () in
        preserve_flight_inputs random chain key (B.loc_union (B.loc_buffer share) (B.loc_buffer shared)) ready exchanged;
        assert (B.as_seq exchanged client == B.as_seq entry client /\ B.as_seq exchanged random == B.as_seq entry random /\
          B.as_seq exchanged chain == B.as_seq entry chain /\ B.as_seq exchanged key == B.as_seq entry key /\
          B.get exchanged st (U32.v o_aesok) == B.get entry st (U32.v o_aesok) /\
          phase_at exchanged st == phase_at entry st);
        let written = send_hybrid_flight st tr chain clen key random client len sid sid_len peer share shared suite alpn out ad in
        let sent = get () in
        assert (U32.v written <= 20480 /\ (written == 0ul ==> phase_at sent st == phase_at entry st));
        assert (written <> 0ul ==> phase_at sent st == 1uy /\
          completed_hybrid_flight (B.as_seq sent st) aes (B.as_seq entry client) (B.as_seq entry random)
            (B.as_seq entry chain) (B.as_seq entry key) (transcript sent st tr)
            (S.slice (B.as_seq sent out) 0 (U32.v written)));
        written
      end
      else begin
        KEM.wipe_shared shared;
        0ul
      end
    end in
  let done_flight = get () in
  pop_frame ();
  let final = get () in
  B.modifies_fresh_frame_popped entry frame (flight_writes st tr out ad) done_flight final;
  assert (B.as_seq final st == B.as_seq done_flight st /\
          transcript final st tr == transcript done_flight st tr /\ B.as_seq final out == B.as_seq done_flight out);
  result
