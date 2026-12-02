module Tls.NativeEpoch

module App = Tls.ApplicationDriver
module B = LowStar.Buffer
module Driver = Tls.DriverProgress
module Hs = Tls.HandshakeDriver
module HsBytes = Tls.HandshakeBytes
module HS = FStar.HyperStack
module Hello = Tls.Hello
module Http = Tls.HttpTrace
module Prefix = Tls.RecordPrefix
module Reactor = Tls.Reactor
module S = FStar.Seq
module Snapshot = Tls.ReactorSnapshot
module Trace = Tls.Trace
module U8 = FStar.UInt8
module U32 = FStar.UInt32
open Tls.Util
open Tls.State
open Tls.Conn

#set-options "--fuel 2 --ifuel 1 --split_queries always --z3rlimit 400"

(* This is ghost state. The native key and IV slots stay inside the core. *)
noextract let waiting_epoch
    (#now:nat) (#c:Hs.connection) (#trace:Hs.history now c)
    (history:HsBytes.observed_history now c trace) (model:Trace.handshake_model)
    (native:state_bytes) : prop =
  Hs.WaitingForFinished? c.handshake /\ c.suite == Some model.suite /\
  Trace.waiting_for_finished native model /\
  (HsBytes.collect_observed_bytes history).output.staged == model.server_wire

(* The source of the epoch is the successful native input report, with
   the ClientHello bytes that were pending in this driver iteration. *)
noextract let observe_server_epoch
    (#now:nat) (#c:Hs.connection{c.position == Hs.Driving /\
      Driver.next_action c.drive true c.reply_active == Driver.ReceiveTls /\ Hs.WaitingForHello? c.handshake})
    (#trace:Hs.history now c) (prior:HsBytes.observed_history now c trace)
    (live:Snapshot.iteration{Snapshot.agrees (Reactor.HandshakeHistory trace prior) live})
    (at:nat{now <= at}) (before after:HS.mem)
    (st:stb{B.live before st /\ B.live after st /\ Prefix.native_handshake_phase c before st})
    (tr:trb{B.live after tr})
    (chain:ibuf{B.live before chain /\ B.length chain <= 12000})
    (key:ibuf{B.live before key /\ B.length key == 32})
    (rnd:ibuf{B.live before rnd /\ B.length rnd == 96})
    (wire:ibuf{B.live before wire /\ B.as_seq before wire == live.wire})
    (out:ibuf{B.live after out /\ B.length out == 20480}) (res:resb{B.live after res})
    (length:nat{reported_server_flight before after st tr chain key rnd wire out res length})
  : GTot (model:Trace.handshake_model{
      Trace.modeled_handshake (S.slice (B.as_seq before wire) 5 (5 + length)) c.aes_enabled
        (B.as_seq before chain) (B.as_seq before key) (B.as_seq before rnd) == Some model /\
      Trace.observed_flight after st tr out res model (5 + length)} &
    next:Hs.connection{
      Hs.next c at (Hs.TlsResult (Hs.ServerFlight (5 + length) (S.length model.server_wire) model.suite) false)
        == Some next /\ next.position == Hs.Driving} &
    recorded:HsBytes.observed_history at next
      (Hs.Step trace at (Hs.TlsResult (Hs.ServerFlight (5 + length) (S.length model.server_wire) model.suite) false) next){
      waiting_epoch recorded model (B.as_seq after st) /\
      (HsBytes.collect_observed_bytes recorded).output.queued == model.server_wire /\
      (HsBytes.collect_observed_bytes recorded).output.written == S.empty}) =
  let reactor_prior = Reactor.HandshakeHistory trace prior in
  Snapshot.capture_agrees reactor_prior live;
  let model = Trace.reconstruct_reported_flight before after st tr chain key rnd wire out res length in
  let count = 5 + length in
  let emitted = U32.v (B.get after res 1) in
  let data = S.slice (B.as_seq after out) 0 emitted in
  S.lemma_len_slice (B.as_seq after out) 0 emitted;
  assert (data == model.server_wire);
  let client = S.slice (B.as_seq before wire) 5 count in
  Hello.select_enabled_suite (S.slice client 4 (S.length client)) c.aes_enabled;
  assert (model.suite == 1uy ==> c.aes_enabled);
  let report = Hs.ServerFlight count emitted model.suite in
  let event = Hs.TlsResult report false in
  let (| next, _ |) = Snapshot.advance_live_handshake_receive reactor_prior at live (Some report) data false in
  HsBytes.first_flight_is_exact_staged_output prior at count emitted model.suite false next data;
  let recorded = HsBytes.ObserveStep prior at event next data in
  (| model, next, recorded |)

let frames_waiting_epoch (event:Hs.event) : Tot bool =
  match event with
  | Hs.SocketReady _ _ | Hs.SocketWrite _ _ | Hs.AwaitInput _ | Hs.HalfClose _ _ | Hs.Sweep | Hs.StopServer
  | Hs.TlsResult Hs.NeedMore _ | Hs.TlsResult Hs.CompatibilityCcs _ -> true
  | _ -> false

(* Both native no-progress input and compatibility CCS have whole-state
   frame contracts. The caller uses the same relation for transport-only steps. *)
let continuing_handshake_input_frames_state (before after:HS.mem) (st:stb)
    (wire:Spec.bytes) (res:resb)
  : Lemma
      (requires phase_at before st == 1uy /\ phase_at after st == 1uy /\
        B.get after res 3 == 0ul /\ handshake_input_result before after st wire res /\
        ((incomplete_record wire \/ compatibility_ccs_record wire) ==>
          B.as_seq after st == B.as_seq before st))
      (ensures B.as_seq after st == B.as_seq before st) =
  if B.get after res 0 = 0ul then assert (incomplete_record wire)
  else assert (compatibility_ccs_record wire)

noextract let preserve_waiting_epoch
    (#now:nat) (#c:Hs.connection) (#trace:Hs.history now c)
    (prior:HsBytes.observed_history now c trace) (model:Trace.handshake_model)
    (native:state_bytes{waiting_epoch prior model native})
    (at:nat{now <= at}) (event:Hs.event{frames_waiting_epoch event})
    (next:Hs.connection{Hs.next c at event == Some next})
    (data:Spec.bytes{S.length data == HsBytes.observed_length c next event})
    (after:state_bytes{after == native})
  : GTot (recorded:HsBytes.observed_history at next (Hs.Step trace at event next){
      recorded == HsBytes.ObserveStep prior at event next data /\ waiting_epoch recorded model after}) =
  Hs.reachable_handshake_has_no_http_work trace;
  Hs.next_preserves_handshake_invariant c next at event;
  Hs.next_keeps_cipher_selection c next at event;
  HsBytes.step_preserves_staged_output prior at event next data;
  HsBytes.ObserveStep prior at event next data

(* These premises are the phase-1-to-phase-2 branch of Tls.Conn.input. *)
noextract let observe_finished_epoch
    (#now:nat) (#c:Hs.connection{c.position == Hs.Driving /\
      Driver.next_action c.drive true c.reply_active == Driver.ReceiveTls})
    (#trace:Hs.history now c) (prior:HsBytes.observed_history now c trace)
    (live:Snapshot.iteration{Snapshot.agrees (Reactor.HandshakeHistory trace prior) live})
    (at:nat{now <= at}) (model:Trace.handshake_model)
    (before after:HS.mem) (st:stb{waiting_epoch prior model (B.as_seq before st)})
    (wire:Spec.bytes{wire == live.wire /\ 5 <= S.length wire /\ S.index wire 0 == 23uy}) (res:resb)
    (length:nat{length == read_be16 wire 3 /\ length <= 16640 /\ 5 + length <= S.length wire /\
      authenticated_client_finished before st wire length /\
      client_finished_result (B.as_seq before st) (B.as_seq after st) (B.as_seq after res) (5 + length)})
  : GTot (next:Hs.connection{next.position == Hs.Application /\
      Hs.next c at (Hs.TlsResult (Hs.ClientFinished (5 + length)) false) == Some next} &
    step:Reactor.transition at (Reactor.Handshaking c) (Reactor.handshake_destination next){
      step == Reactor.HandshakeStep (Hs.TlsResult (Hs.ClientFinished (5 + length)) false) next S.empty /\
      (let seen = Reactor.advance (Reactor.HandshakeHistory trace prior) at step in
       Reactor.written_wire seen == model.server_wire /\
       Reactor.pending_wire seen == S.slice wire (5 + length) (S.length wire)) /\
      Trace.modeled_client_finished model wire} &
    Trace.application_history model (B.as_seq after st) 0 0) =
  Trace.accepted_finished_matches_model before after st model wire res;
  let reactor_prior = Reactor.HandshakeHistory trace prior in
  Snapshot.capture_agrees reactor_prior live;
  let report = Hs.ClientFinished (5 + length) in
  let event = Hs.TlsResult report false in
  let (| next, step |) = Snapshot.advance_live_handshake_receive reactor_prior at live (Some report) S.empty false in
  HsBytes.step_preserves_staged_output prior at event next S.empty;
  let recorded = HsBytes.ObserveStep prior at event next S.empty in
  let _ = HsBytes.completed_handshake_bytes recorded in
  (| next, step, Trace.ApplicationStart (B.as_seq after st) |)

(* The existing receive bridge identifies both prefixes from the same native
   report. Extend the epoch history only when that report delivered a record. *)
noextract let advance_application_delivery
    (model:Trace.handshake_model) (#reads #writes:nat)
    (before after:HS.mem) (st:stb)
    (prior:Trace.application_history model (B.as_seq before st) reads writes)
    (wire:ibuf) (out:ibuf{B.length out >= 24}) (app:ibuf)
    (res:resb{application_input_result before after st wire out app res})
    (consumed:pos) (appended:nat)
    (data:Spec.bytes{
      Http.reported_application_input after res None (App.Delivered consumed appended) /\
      Http.native_application_receive_bytes after after out app res (App.Delivered consumed appended) data})
  : GTot (next:Trace.application_history model (B.as_seq after st) (reads + 1) writes{
      5 <= S.length (B.as_seq before wire) /\ consumed == 5 + read_be16 (B.as_seq before wire) 3 /\
      Trace.modeled_client_application_at model (Trace.client_sequence (B.as_seq before st))
        (B.as_seq before wire) data}) =
  Trace.application_history_counts model prior;
  Trace.accepted_application_matches_model before after st wire out app res model;
  Trace.ApplicationReceive prior (B.as_seq after st)

noextract let advance_application_sealing
    (model:Trace.handshake_model) (#reads #writes:nat)
    (before after:HS.mem) (st:stb)
    (prior:Trace.application_history model (B.as_seq before st) reads writes)
    (plain:ibuf{B.length plain <= 16384}) (out:ibuf{B.length out >= B.length plain + 22})
    (written:nat{Trace.successful_application_seal before after st plain out written})
  : GTot (next:Trace.application_history model (B.as_seq after st) reads (writes + 1){
      Trace.sent_application before after st plain out model written}) =
  Trace.application_history_counts model prior;
  Trace.accepted_application_seal_matches_model before after st plain out model written;
  Trace.ApplicationSeal prior (B.as_seq after st)
