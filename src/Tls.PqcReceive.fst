module Tls.PqcReceive

open Tls.State
open Tls.Util
module Abi = Tls.ReceiveAbi
module B = LowStar.Buffer
module Conn = Tls.Conn
module Hybrid = Tls.PqcHybrid
module Peer = Tls.PqcPeer
module S = FStar.Seq
module Seq = Tls.Sequence
module Spec = Tls.Spec
module Trace = Tls.Trace
module U32 = FStar.UInt32

#set-options "--fuel 2 --ifuel 1 --z3rlimit 500 --split_queries always"

noextract type successful_hello = call:Abi.input_call{
  call.Abi.mode == Abi.HybridHello /\ B.get call.Abi.after call.Abi.result 0 <> 0ul /\
  B.get call.Abi.after call.Abi.result 3 == 0ul}

noextract let received_client_hello (call:successful_hello) : GTot Peer.client_hello =
  S.slice (B.as_seq call.Abi.before call.Abi.wire) 5 (U32.v (B.get call.Abi.after call.Abi.result 0))

noextract let emitted_server_flight (call:successful_hello) : GTot Spec.bytes =
  S.slice (B.as_seq call.Abi.after call.Abi.output) 0 (U32.v (B.get call.Abi.after call.Abi.result 1))

noextract let server_flight_model (call:successful_hello)
  : GTot (model:Trace.handshake_model{
      Trace.waiting_for_finished (B.as_seq call.Abi.after call.Abi.state) model /\
      model.Trace.server_wire == emitted_server_flight call /\
      model.Trace.server_transcript == transcript call.Abi.after call.Abi.state call.Abi.transcript_buffer /\
      (model.Trace.suite == 1uy ==> B.get call.Abi.before call.Abi.state (U32.v o_aesok) == 1uy) /\
      Some? (Spec.P256.secret_to_public (Spec.lift (B.as_seq call.Abi.before call.Abi.key)))}) =
  Peer.completed_server_model (B.as_seq call.Abi.after call.Abi.state)
    (B.get call.Abi.before call.Abi.state (U32.v o_aesok) = 1uy)
    (received_client_hello call) (B.as_seq call.Abi.before call.Abi.entropy)
    (B.as_seq call.Abi.before call.Abi.chain) (B.as_seq call.Abi.before call.Abi.key)
    (transcript call.Abi.after call.Abi.state call.Abi.transcript_buffer) (emitted_server_flight call)

noextract let accepted_finished (hello:successful_hello) (finished:Abi.input_call) : prop =
  finished.Abi.state == hello.Abi.state /\ finished.Abi.transcript_buffer == hello.Abi.transcript_buffer /\
  B.as_seq finished.Abi.before finished.Abi.state == B.as_seq hello.Abi.after hello.Abi.state /\
  phase_at finished.Abi.after finished.Abi.state == 2uy

private let received_finished_record (call:Abi.input_call)
  : Lemma
      (requires phase_at call.Abi.before call.Abi.state == 1uy /\ phase_at call.Abi.after call.Abi.state == 2uy)
      (ensures (let input = B.as_seq call.Abi.before call.Abi.wire in
        5 <= S.length input /\ S.index input 0 == 23uy /\
        (let length = read_be16 input 3 in
         length <= 16640 /\ 5 + length <= S.length input /\
         Conn.authenticated_client_finished call.Abi.before call.Abi.state input length /\
         Conn.client_finished_result (B.as_seq call.Abi.before call.Abi.state) (B.as_seq call.Abi.after call.Abi.state)
           (B.as_seq call.Abi.after call.Abi.result) (5 + length)))) =
  match call.Abi.mode with
  | Abi.HybridHello -> assert (phase_at call.Abi.before call.Abi.state == 0uy)
  | Abi.Records app ->
      assert (phase_at call.Abi.after call.Abi.state <> 1uy);
      assert (Abi.classical_input_result call.Abi.before call.Abi.after call.Abi.state
        call.Abi.transcript_buffer call.Abi.chain call.Abi.key call.Abi.entropy
        call.Abi.wire call.Abi.output app call.Abi.result)

let hybrid_finished_establishes_server (hello:successful_hello) (finished:Abi.input_call)
  : Lemma (requires accepted_finished hello finished)
      (ensures (let model = server_flight_model hello in
        Trace.modeled_client_finished model (B.as_seq finished.Abi.before finished.Abi.wire) /\
        Trace.application_epochs (B.as_seq finished.Abi.after finished.Abi.state) model
          Seq.sequence_zero Seq.sequence_zero)) =
  let model = server_flight_model hello in
  received_finished_record finished;
  Trace.accepted_finished_matches_model finished.Abi.before finished.Abi.after finished.Abi.state model
    (B.as_seq finished.Abi.before finished.Abi.wire) finished.Abi.result;
  Trace.initial_application_epochs (B.as_seq finished.Abi.after finished.Abi.state) model

(* Compose receipts for the two native calls without consulting mutable buffers
   after the snapshots were taken. Input after the Finished record may remain pending. *)
let hybrid_receive_establishes_peer (hello:successful_hello) (finished:Abi.input_call)
    (scalar:Hybrid.bytes 32) (kem_key:Peer.encapsulation_key) (decapsulate:Peer.decapsulation)
  : Lemma
      (requires accepted_finished hello finished /\
        Peer.kem_agreement kem_key decapsulate /\
        Peer.offered_client_share (received_client_hello hello)
          (Hybrid.client_share kem_key (Spec.x25519_public scalar)))
      (ensures exists (model:Trace.handshake_model).
        Peer.derive_peer_model scalar decapsulate model.Trace.suite (received_client_hello hello)
          (emitted_server_flight hello) == Some model /\
        Trace.modeled_client_finished model (B.as_seq finished.Abi.before finished.Abi.wire) /\
        Trace.application_epochs (B.as_seq finished.Abi.after finished.Abi.state) model
          Seq.sequence_zero Seq.sequence_zero) =
  let client = received_client_hello hello in
  let wire = emitted_server_flight hello in
  let hello_state = B.as_seq hello.Abi.after hello.Abi.state in
  let messages = transcript hello.Abi.after hello.Abi.state hello.Abi.transcript_buffer in
  let aes = B.get hello.Abi.before hello.Abi.state (U32.v o_aesok) = 1uy in
  let random = B.as_seq hello.Abi.before hello.Abi.entropy in
  let chain = B.as_seq hello.Abi.before hello.Abi.chain in
  let key = B.as_seq hello.Abi.before hello.Abi.key in
  Peer.honest_completed_flight hello_state aes client random chain key messages wire scalar kem_key decapsulate;
  let input = B.as_seq finished.Abi.before finished.Abi.wire in
  let next = B.as_seq finished.Abi.after finished.Abi.state in
  let conclusion (model:Trace.handshake_model) : prop =
    Peer.derive_peer_model scalar decapsulate model.Trace.suite client wire == Some model /\
    Trace.modeled_client_finished model input /\
    Trace.application_epochs next model Seq.sequence_zero Seq.sequence_zero in
  FStar.Classical.exists_elim (exists (model:Trace.handshake_model). conclusion model)
    #(Trace.handshake_model)
    #(fun model -> Peer.derive_peer_model scalar decapsulate model.Trace.suite client wire == Some model /\
      model.Trace.server_transcript == messages /\ Trace.waiting_for_finished hello_state model) ()
    (fun model ->
      received_finished_record finished;
      Trace.accepted_finished_matches_model finished.Abi.before finished.Abi.after finished.Abi.state model input
        finished.Abi.result;
      Trace.initial_application_epochs next model;
      FStar.Classical.exists_intro conclusion model)
