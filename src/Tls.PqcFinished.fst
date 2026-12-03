module Tls.PqcFinished

module Conn = Tls.Conn
module Hybrid = Tls.PqcHybrid
module Kdf = Tls.Kdf
module Pqc = Tls.PqcServer
module S = FStar.Seq
module Server = Tls.Server
module Spec = Tls.Spec
module State = Tls.State
module U8 = FStar.UInt8
module U32 = FStar.UInt32

#set-options "--fuel 1 --ifuel 1 --z3rlimit 250 --split_queries always"

noextract let client_finished (client:Spec.bytes{4 <= S.length client /\ S.length client <= 4100})
    (random:Hybrid.bytes 128) (messages:Spec.bytes{S.length messages <= 20480}) (m:Pqc.flight_material)
  : Hybrid.bytes 32 =
  let suite = U8.v (S.index m.keyed (U32.v State.o_suite)) in
  let hello = Spec.server_hello_for_group (S.slice random 0 32) m.session_id (4864 + suite) 4588 m.server_share in
  let handshake_secret = Spec.handshake_secret m.shared_secret in
  let client_secret = Spec.derive_secret handshake_secret (Spec.lit_bytes "c hs traffic")
    (Spec.sha256 (S.append client hello)) in
  Spec.finished_verify client_secret (Spec.sha256 messages)

(* The ordinary phase-1 verifier reads the client handshake secret and
   transcript hash installed by the hybrid flight. *)
private let finished_for_material (after:State.state_bytes) (aes alpn:bool)
    (client:Spec.bytes{4 <= S.length client /\ S.length client <= 4100}) (random:Hybrid.bytes 128)
    (chain:Spec.bytes{S.length chain <= 12000}) (key:Hybrid.bytes 32)
    (messages:Spec.bytes{S.length messages <= 20480}) (wire:Spec.bytes) (m:Pqc.flight_material)
  : Lemma (requires Pqc.flight_matches after aes alpn client random chain key messages wire m)
          (ensures Conn.expected_client_verify_data after == client_finished client random messages m) =
  let suite = U8.v (S.index m.keyed (U32.v State.o_suite)) in
  let hello = Spec.server_hello_for_group (S.slice random 0 32) m.session_id (4864 + suite) 4588 m.server_share in
  let plain = Spec.server_hello_records hello (S.length m.session_id > 0) in
  let both = S.append client hello in
  let encrypted = S.slice wire (S.length plain) (S.length wire) in
  let signed_random = S.slice random 0 96 in
  reveal_opaque (`%Kdf.handshake_schedule) (Kdf.handshake_schedule m.keyed m.shared_secret both);
  reveal_opaque (`%Server.completed_flight)
    (Server.completed_flight m.keyed after both messages alpn chain key signed_random encrypted);
  FStar.Classical.exists_elim
    (Conn.expected_client_verify_data after == client_finished client random messages m)
    #(p:Spec.bytes{S.length p <= 12300})
    #(fun p -> Server.flight_result m.keyed after both messages alpn chain key signed_random p encrypted) ()
    (fun _ ->
      S.slice_slice after 8 104 0 32;
      S.slice_slice m.keyed 8 104 0 32;
      assert (S.slice after 8 40 == S.slice m.keyed 8 40))

let after_hybrid_flight (after:State.state_bytes) (aes:bool)
    (client:Spec.bytes{4 <= S.length client /\ S.length client <= 4100}) (random:Hybrid.bytes 128)
    (chain:Spec.bytes{S.length chain <= 12000}) (key:Hybrid.bytes 32)
    (messages:Spec.bytes{S.length messages <= 20480}) (wire:Spec.bytes)
  : Lemma (requires Pqc.completed_hybrid_flight after aes client random chain key messages wire)
          (ensures exists (m:Pqc.flight_material) (alpn:bool).
            Pqc.flight_matches after aes alpn client random chain key messages wire m /\
            Conn.expected_client_verify_data after == client_finished client random messages m) =
  let linked (m:Pqc.flight_material) (alpn:bool) : prop =
    Pqc.flight_matches after aes alpn client random chain key messages wire m /\
    Conn.expected_client_verify_data after == client_finished client random messages m in
  let goal = exists (m:Pqc.flight_material) (alpn:bool). linked m alpn in
  reveal_opaque (`%Pqc.completed_hybrid_flight)
    (Pqc.completed_hybrid_flight after aes client random chain key messages wire);
  FStar.Classical.exists_elim goal #Pqc.flight_material
    #(fun m -> exists (alpn:bool). Pqc.flight_matches after aes alpn client random chain key messages wire m) ()
    (fun m -> FStar.Classical.exists_elim goal #bool
      #(fun a -> Pqc.flight_matches after aes a client random chain key messages wire m) ()
      (fun a ->
        finished_for_material after aes a client random chain key messages wire m;
        FStar.Classical.exists_intro (linked m) a;
        FStar.Classical.exists_intro (fun material -> exists (alpn:bool). linked material alpn) m))
