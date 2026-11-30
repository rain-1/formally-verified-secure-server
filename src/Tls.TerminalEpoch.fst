module Tls.TerminalEpoch

module App = Tls.ApplicationDriver
module B = LowStar.Buffer
module HS = FStar.HyperStack
module Http = Tls.HttpTrace
module S = FStar.Seq
module Trace = Tls.Trace
module U32 = FStar.UInt32
open Tls.Util
open Tls.State
open Tls.Conn
open Tls.Sequence

#set-options "--fuel 2 --ifuel 1 --split_queries always --z3rlimit 400"

noextract let read_effect (model:Trace.handshake_model) (before after:state_bytes)
    (opened:bool) : prop =
  Trace.application_state before model /\
  (if opened then Trace.application_record_step model before after Trace.ClientToServer
   else after == before)

noextract let modeled_peer_alert (model:Trace.handshake_model) (sequence:record_sequence)
    (wire:Spec.bytes) : prop =
  5 <= S.length wire /\ S.index wire 0 == 23uy /\
  (let length = read_be16 wire 3 in
   17 <= length /\ length <= 16640 /\ 5 + length <= S.length wire /\
   (match Trace.open_at_sequence model.suite model.client_application sequence wire length with
    | None -> False
    | Some plain -> exists (n:nat). inner_type plain n 21uy))

(* The native driver recognizes the authenticated inner content type. This
   contract leaves interpretation of the alert payload to a separate policy. *)
let shutdown_input_matches_epoch (model:Trace.handshake_model)
    (before after:HS.mem) (st:stb) (wire:ibuf) (out:ibuf{B.length out >= 24})
    (app:ibuf) (res:resb)
  : Lemma
      (requires Trace.application_state (B.as_seq before st) model /\
        application_input_result before after st wire out app res /\ B.get after res 3 == 2ul)
      (ensures
        (let input = B.as_seq before wire in
         let state = B.as_seq before st in
         5 <= S.length input /\ U32.v (B.get after res 0) == 5 + read_be16 input 3 /\
         U32.v (B.get after res 0) <= S.length input /\
         B.get after res 1 == 0ul /\ B.get after res 2 == 0ul /\
         B.as_seq after app == B.as_seq before app /\ B.as_seq after out == B.as_seq before out /\
         read_effect model state (B.as_seq after st) (S.index input 0 <> 21uy) /\
         (S.index input 0 <> 21uy ==> modeled_peer_alert model (Trace.client_sequence state) input))) =
  let input = B.as_seq before wire in
  let state = B.as_seq before st in
  assert (5 <= S.length input);
  let length = read_be16 input 3 in
  assert (length <= 16640 /\ 5 + length <= S.length input);
  let kind = S.index input 0 in
  assert (application_record_result before after st input kind length out app res);
  if kind <> 21uy then begin
    S.lemma_index_slice state 180 188 0;
    S.lemma_index_slice state 180 188 1;
    assert (17 <= length);
    assert (incoming_plaintext before st input length ==
      Trace.open_at_sequence model.suite model.client_application (Trace.client_sequence state) input length);
    Trace.received_record_advances_epoch state (B.as_seq after st) model
  end

noextract let terminal_counts (model:Trace.handshake_model) (state:state_bytes)
    (reads writes:nat) : prop =
  Trace.application_state state model /\
  sequence_value (Trace.client_sequence state) == reads /\ reads <= sequence_limit /\
  sequence_value (Trace.server_sequence state) == writes /\ writes <= write_sequence_limit model.suite

private let committed_read_counts (model:Trace.handshake_model)
    (#before:state_bytes) (#reads #writes:nat)
    (prior:Trace.application_history model before reads writes) (received:state_bytes) (opened:bool)
  : Lemma
      (requires read_effect model before received opened)
      (ensures terminal_counts model received (reads + (if opened then 1 else 0)) writes) =
  Trace.application_history_counts model prior;
  if opened then assert (Trace.application_record_step model before received Trace.ClientToServer)

let terminal_epoch_counts (model:Trace.handshake_model)
    (#before:state_bytes) (#reads #writes:nat)
    (prior:Trace.application_history model before reads writes)
    (received after:state_bytes) (opened:bool) (level desc:FStar.UInt8.t) (alert:Spec.bytes)
  : Lemma
      (requires read_effect model before received opened /\
        Trace.application_alert_step model received after level desc alert)
      (ensures terminal_counts model after (reads + (if opened then 1 else 0))
        (writes + (if S.length alert = 0 then 0 else 1))) =
  committed_read_counts model prior received opened;
  if S.length alert <> 0 then
    assert (Trace.application_record_step model received after Trace.ServerToClient)

private let rejected_record_matches_epoch (model:Trace.handshake_model) (#reads #writes:nat)
    (before:HS.mem) (st:stb) (after:state_bytes) (wire:Spec.bytes)
    (prior:Trace.application_history model (B.as_seq before st) reads writes)
    (length:nat{length <= 16640 /\ 5 + length <= S.length wire})
    (kind:FStar.UInt8.t) (capacity:nat) (out:Spec.bytes{S.length out >= 24})
    (written:nat{written <= S.length out})
  : Lemma
      (requires rejected_application_record before st after wire kind length capacity out written)
      (ensures exists (reason:application_rejection_reason) (opened:state_bytes).
        application_rejection_cause before st wire kind length capacity reason /\
        read_effect model (B.as_seq before st) opened (rejection_consumes_sequence reason) /\
        Trace.application_alert_step model opened after 2uy (rejection_alert reason) (S.slice out 0 written) /\
        terminal_counts model after (reads + (if rejection_consumes_sequence reason then 1 else 0))
          (writes + (if written = 0 then 0 else 1))) =
  let state = B.as_seq before st in
  let cause (reason:application_rejection_reason) (opened:state_bytes) =
    application_rejection_cause before st wire kind length capacity reason /\
    application_rejection_effect state opened after out written reason in
  let verified (reason:application_rejection_reason) (opened:state_bytes) =
    application_rejection_cause before st wire kind length capacity reason /\
    read_effect model state opened (rejection_consumes_sequence reason) /\
    Trace.application_alert_step model opened after 2uy (rejection_alert reason) (S.slice out 0 written) /\
    terminal_counts model after (reads + (if rejection_consumes_sequence reason then 1 else 0))
      (writes + (if written = 0 then 0 else 1)) in
  let conclusion = exists (reason:application_rejection_reason) (opened:state_bytes). verified reason opened in
  reveal_opaque (`%rejected_application_record)
    (rejected_application_record before st after wire kind length capacity out written);
  Trace.application_history_counts model prior;
  FStar.Classical.exists_elim conclusion #application_rejection_reason
    #(fun reason -> exists (opened:state_bytes). cause reason opened) ()
    (fun reason ->
      FStar.Classical.exists_elim conclusion #state_bytes #(cause reason) ()
        (fun opened ->
          (if rejection_consumes_sequence reason then begin
            assert (read_record_ready before st);
            S.lemma_index_slice state 180 188 0;
            S.lemma_index_slice state 180 188 1;
            Trace.received_record_advances_epoch state opened model
          end);
          assert (Trace.application_state opened model /\ written <= 24);
          Trace.certify_application_alert model opened after 2uy (rejection_alert reason) out written;
          terminal_epoch_counts model prior opened after (rejection_consumes_sequence reason) 2uy
            (rejection_alert reason) (S.slice out 0 written);
          FStar.Classical.exists_intro (verified reason) opened;
          FStar.Classical.exists_intro (fun r -> exists (s:state_bytes). verified r s) reason))

(* Oversized headers consume the supplied span. A complete rejected record
   consumes only its own span, and its cause determines whether it used a nonce. *)
let fatal_input_matches_epoch (model:Trace.handshake_model) (#reads #writes:nat)
    (before after:HS.mem) (st:stb) (wire:ibuf) (out:ibuf{B.length out >= 24})
    (app:ibuf) (res:resb)
    (prior:Trace.application_history model (B.as_seq before st) reads writes)
  : Lemma
      (requires application_input_result before after st wire out app res /\ B.get after res 3 == 1ul /\
        U32.v (B.get after res 1) <= B.length out)
      (ensures
        (let input = B.as_seq before wire in
         let state = B.as_seq before st in
         let next = B.as_seq after st in
         let written = U32.v (B.get after res 1) in
         let alert = S.slice (B.as_seq after out) 0 written in
         let consumed = U32.v (B.get after res 0) in
         B.get after res 2 == 0ul /\ B.as_seq after app == B.as_seq before app /\
         5 <= S.length input /\ 0 < consumed /\
         Http.reported_application_input after res None (App.Terminal consumed written) /\
         Http.native_application_receive_bytes after after out app res (App.Terminal consumed written) alert /\
         (let length = read_be16 input 3 in
          if length > 16640 then
            consumed == S.length input /\ Trace.application_alert_step model state next 2uy 22uy alert /\
            terminal_counts model next reads (writes + (if written = 0 then 0 else 1))
          else
            consumed == 5 + length /\ consumed <= S.length input /\
            (exists (reason:application_rejection_reason) (opened:state_bytes).
              application_rejection_cause before st input (S.index input 0) length (B.length app) reason /\
              read_effect model state opened (rejection_consumes_sequence reason) /\
              Trace.application_alert_step model opened next 2uy (rejection_alert reason) alert /\
              terminal_counts model next (reads + (if rejection_consumes_sequence reason then 1 else 0))
                (writes + (if written = 0 then 0 else 1)))))) =
  let input = B.as_seq before wire in
  let output = B.as_seq after out in
  let state = B.as_seq before st in
  let next = B.as_seq after st in
  let written = U32.v (B.get after res 1) in
  assert (5 <= S.length input);
  let length = read_be16 input 3 in
  if length > 16640 then begin
    Trace.application_history_counts model prior;
    assert (written <= 24);
    Trace.certify_application_alert model state next 2uy 22uy output written;
    terminal_epoch_counts model prior state next false 2uy 22uy (S.slice output 0 written)
  end
  else begin
    assert (5 + length <= S.length input);
    rejected_record_matches_epoch model before st next input prior length (S.index input 0) (B.length app) output written
  end

(* The close wrapper runs after input has committed the received record.
   A checked zero-byte reply is a successful close report with no write. *)
let shutdown_reply_matches_epoch (model:Trace.handshake_model) (#reads #writes:nat)
    (before received after:HS.mem) (st:stb)
    (prior:Trace.application_history model (B.as_seq before st) reads writes)
    (wire:ibuf) (out:ibuf{B.length out >= 24}) (app:ibuf) (res:resb)
    (written:nat{written <= 24})
  : Lemma
      (requires application_input_result before received st wire out app res /\ B.get received res 3 == 2ul /\
        alert_output received st 1uy 0uy (B.as_seq after out) written after)
      (ensures
        (let state = B.as_seq before st in
         let input = B.as_seq before wire in
         let alert = S.slice (B.as_seq after out) 0 written in
         5 <= S.length input /\ U32.v (B.get received res 0) == 5 + read_be16 input 3 /\
         (written == 0 \/ written == 24) /\
         (let result = App.Terminal (5 + read_be16 input 3) written in
          Http.reported_application_input received res (Some written) result /\
          Http.native_application_receive_bytes received after out app res result alert) /\
         B.as_seq received app == B.as_seq before app /\
         (S.index input 0 <> 21uy ==> modeled_peer_alert model (Trace.client_sequence state) input) /\
         Trace.close_notify_step model (B.as_seq received st) (B.as_seq after st) alert /\
         terminal_counts model (B.as_seq after st) (reads + (if S.index input 0 = 21uy then 0 else 1))
           (writes + (if written = 0 then 0 else 1)))) =
  Trace.application_history_counts model prior;
  shutdown_input_matches_epoch model before received st wire out app res;
  let opened = S.index (B.as_seq before wire) 0 <> 21uy in
  let output = B.as_seq after out in
  Trace.certify_application_alert model (B.as_seq received st) (B.as_seq after st) 1uy 0uy output written;
  terminal_epoch_counts model prior (B.as_seq received st) (B.as_seq after st) opened 1uy 0uy
    (S.slice output 0 written)

let local_close_matches_epoch (model:Trace.handshake_model) (#reads #writes:nat)
    (before after:HS.mem) (st:stb)
    (prior:Trace.application_history model (B.as_seq before st) reads writes)
    (out:ibuf{B.length out >= 24}) (written:nat{written <= 24})
  : Lemma
      (requires alert_output before st 1uy 0uy (B.as_seq after out) written after)
      (ensures
        (let alert = S.slice (B.as_seq after out) 0 written in
         Trace.close_notify_step model (B.as_seq before st) (B.as_seq after st) alert /\
         terminal_counts model (B.as_seq after st) reads (writes + (if written = 0 then 0 else 1)))) =
  let state = B.as_seq before st in
  let output = B.as_seq after out in
  Trace.application_history_counts model prior;
  Trace.certify_application_alert model state (B.as_seq after st) 1uy 0uy output written;
  terminal_epoch_counts model prior state (B.as_seq after st) false 1uy 0uy (S.slice output 0 written)

(* The failure report refers to the committed input call. The wrapper can
   fail while producing or staging the reply, after this state was reached. *)
let shutdown_failure_keeps_committed_read (model:Trace.handshake_model) (#reads #writes:nat)
    (before received:HS.mem) (st:stb)
    (prior:Trace.application_history model (B.as_seq before st) reads writes)
    (wire:ibuf) (out:ibuf{B.length out >= 24}) (app:ibuf)
    (res:resb{application_input_result before received st wire out app res})
    (consumed:pos{Http.reported_application_input received res None (App.ShutdownOutputFailed consumed)})
  : Lemma
      (let input = B.as_seq before wire in
       5 <= S.length input /\ consumed == 5 + read_be16 input 3 /\ consumed <= S.length input /\
       B.as_seq received app == B.as_seq before app /\
       terminal_counts model (B.as_seq received st) (reads + (if S.index input 0 = 21uy then 0 else 1)) writes) =
  Trace.application_history_counts model prior;
  shutdown_input_matches_epoch model before received st wire out app res;
  committed_read_counts model prior (B.as_seq received st) (S.index (B.as_seq before wire) 0 <> 21uy)
