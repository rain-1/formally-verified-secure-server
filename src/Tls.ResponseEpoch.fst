module Tls.ResponseEpoch

module App = Tls.ApplicationDriver
module B = LowStar.Buffer
module Chunks = Tls.ResponseChunk
module Conn = Tls.Conn
module Driver = Tls.DriverProgress
module Epoch = Tls.ConnectionEpoch
module Gate = Tls.ReceiveGateEpoch
module HS = FStar.HyperStack
module Hs = Tls.HandshakeDriver
module Http = Tls.HttpTrace
module Poll = Tls.ReactorPoll
module Reactor = Tls.Reactor
module S = FStar.Seq
module Snapshot = Tls.ReactorSnapshot
module Streams = Tls.ApplicationBytes
module Trace = Tls.Trace
module U32 = FStar.UInt32
module Wake = Tls.WakeEpoch
open FStar.HyperStack.ST
open Tls.State
open Tls.Util

#set-options "--fuel 2 --ifuel 1 --split_queries always --z3rlimit 400"

noextract noeq type measured_seal_call = {
  seal_before: HS.mem;
  seal_after: HS.mem;
  seal_state: st:stb{B.live seal_before st /\ B.live seal_after st};
  seal_plain: plain:ibuf{B.live seal_before plain /\ B.length plain <= 16384};
  seal_out: out:ibuf{B.live seal_after out /\ B.length out >= B.length seal_plain + 22};
  seal_word: n:U32.t{Trace.successful_application_seal seal_before seal_after
    seal_state seal_plain seal_out (U32.v n)};
}

noextract let seal_call_bytes (call:measured_seal_call)
  : GTot (bytes:Tls.Spec.bytes{S.length bytes == U32.v call.seal_word}) =
  let output = B.as_seq call.seal_after call.seal_out in
  S.lemma_len_slice output 0 (U32.v call.seal_word);
  S.slice output 0 (U32.v call.seal_word)

(* A successful public seal produces a witness over the actual plaintext,
   state, and ciphertext buffers. A zero return preserves the state. *)
noextract
val seal_with_witness : st:stb -> plain:ibuf -> len:U32.t{U32.v len == B.length plain /\ U32.v len <= 16384}
  -> out:ibuf{B.length out >= U32.v len + 22}
  -> Stack U32.t
    (requires fun h -> B.live h st /\ B.live h plain /\ B.live h out /\
      B.disjoint st plain /\ B.disjoint st out /\ B.disjoint plain out)
    (ensures fun before word after ->
      B.modifies (B.loc_union (B.loc_buffer out) (B.loc_buffer st)) before after /\
      (if word = 0ul then B.as_seq after st == B.as_seq before st
       else exists (call:measured_seal_call). call.seal_before == before /\ call.seal_after == after /\
         call.seal_state == st /\ call.seal_plain == plain /\ call.seal_out == out /\ call.seal_word == word))

let seal_with_witness st plain len out =
  let before = get () in
  let word = Conn.seal_app st plain len out in
  let after = get () in
  if word <> 0ul then (
    let capture () : Lemma
      (exists (call:measured_seal_call). call.seal_before == before /\ call.seal_after == after /\
        call.seal_state == st /\ call.seal_plain == plain /\ call.seal_out == out /\ call.seal_word == word) =
      let call : measured_seal_call = {
        seal_before = before; seal_after = after; seal_state = st;
        seal_plain = plain; seal_out = out; seal_word = word} in
      FStar.Classical.exists_intro
        (fun c -> c.seal_before == before /\ c.seal_after == after /\ c.seal_state == st /\
          c.seal_plain == plain /\ c.seal_out == out /\ c.seal_word == word) call in
    capture ());
  word

noextract noeq type measured_close_call = {
  before: HS.mem;
  after: HS.mem;
  state: st:stb{B.live before st /\ B.live after st};
  output: out:ibuf{B.live after out /\ B.length out >= 24};
  word: n:U32.t{U32.v n <= 24 /\
    alert_output before state 1uy 0uy (B.as_seq after output) (U32.v n) after};
}

noextract let close_call_bytes (call:measured_close_call)
  : GTot (bytes:Tls.Spec.bytes{S.length bytes == U32.v call.word}) =
  let output = B.as_seq call.after call.output in
  S.lemma_len_slice output 0 (U32.v call.word);
  S.slice output 0 (U32.v call.word)

(* The witness describes the same state and output buffers as the public
   native call, including its zero-byte protected-close result. *)
noextract
val close_with_witness : st:stb -> out:ibuf{B.length out >= 24}
  -> Stack U32.t
    (requires fun h -> B.live h st /\ B.live h out /\ B.disjoint st out)
    (ensures fun before word after ->
      B.modifies (B.loc_union (B.loc_buffer out) (B.loc_buffer st)) before after /\
      (exists (call:measured_close_call). call.before == before /\ call.after == after /\
        call.state == st /\ call.output == out /\ call.word == word))

let close_with_witness st out =
  let before = get () in
  let word = Conn.close_notify st out in
  let after = get () in
  let capture () : Lemma
    (exists (call:measured_close_call). call.before == before /\ call.after == after /\
      call.state == st /\ call.output == out /\ call.word == word) =
    let call : measured_close_call = {before; after; state = st; output = out; word} in
    FStar.Classical.exists_intro
      (fun c -> c.before == before /\ c.after == after /\
        c.state == st /\ c.output == out /\ c.word == word) call in
  capture ();
  word

(* Keep the exact parse witness alive while advancing the server sequence
   and queuing the ciphertext from that same response chunk. *)
noextract let observe_response_seal
    (aes:bool) (#now:nat) (#c:App.connection{c.socket.position == Hs.Driving /\
       App.action c == Driver.Respond /\ 0 < c.socket.drive.response_remaining})
    (#trace:App.history now c) (prior:Streams.observed_history now c trace) (at:nat{now <= at})
    (reply:App.reply{c.active_reply == Some reply /\ c.socket.drive.response_remaining <= reply.length})
    (content:Http.response_content reply) (witness:Http.active_response prior reply content)
    (live:Snapshot.iteration{Snapshot.agrees (Reactor.ApplicationHistory trace prior) live})
    (selected:Snapshot.reply_view{live.reply == Some selected /\
      selected.header == content.header_bytes /\ selected.body == content.body_bytes})
    (model:Trace.handshake_model{live.suite == Some model.suite})
    (before after:HS.mem) (st:stb{B.live before st /\ B.live after st})
    (plain:ibuf{B.live before plain /\ B.length plain ==
        (if c.socket.drive.response_remaining <= 16384 then c.socket.drive.response_remaining else 16384) /\
      B.as_seq before plain == Chunks.response_chunk 16384 selected.header selected.body live.sent})
    (out:ibuf{B.live after out /\ B.length out == 20480})
    (returned:U32.t)
    (written:nat{written == U32.v returned /\ Trace.application_state (B.as_seq before st) model /\
      Trace.successful_application_seal before after st plain out written})
  : GTot (next:App.connection{App.next c at App.Seal == Some next /\ next.active_reply == Some reply} &
      report:Poll.staged_response{Poll.staged_response_matches live report /\ report.seal_ok /\
        report.seal_word == Some returned /\
        report.plaintext == Some (B.as_seq before plain) /\ report.output == S.slice (B.as_seq after out) 0 written /\
        S.length report.output == next.socket.drive.output_pending} &
      observation:Streams.observed_history at next (App.Step trace at App.Seal next) &
      step:Reactor.transition at (Reactor.Established c) (Reactor.Established next){
        Poll.step_matches_seal step report /\
        step == Reactor.ApplicationStep App.Seal next report.output /\
        Reactor.advance (Reactor.ApplicationHistory trace prior) at step ==
          Reactor.ApplicationHistory (App.Step trace at App.Seal next) observation} &
      (Http.active_response observation reply content &
       Epoch.step_report aes (Reactor.ApplicationHistory trace prior) at step
         (Epoch.Application model (Some (B.as_seq before st))) (Epoch.Application model (Some (B.as_seq after st))))) =
  let observed = Reactor.ApplicationHistory trace prior in
  Snapshot.capture_agrees observed live;
  Trace.accepted_application_seal_matches_model before after st plain out model written;
  let (| next, data, seen, retained, step |) =
    Http.observe_native_application_seal prior at reply content witness live selected before after st model plain out written in
  let _ = Snapshot.response_chunk_for_snapshot observed live selected in
  let report:Poll.staged_response = {
    Poll.plaintext = Some (B.as_seq before plain);
    seal_word = Some returned;
    seal_ok = true;
    sent_before = live.sent;
    sent_after = live.sent + B.length plain;
    output = data;
  } in
  let change : Wake.change model App.Seal (Reactor.pending_wire observed) data
      (B.as_seq before st) (Some (B.as_seq after st)) =
    Wake.Sealed (B.as_seq before plain) (B.as_seq after st) in
  let certificate : Wake.application_report model observed at (B.as_seq before st) step (Some (B.as_seq after st)) =
    Wake.RecordedApplication #model #now #(Reactor.Established c) #observed #at #(B.as_seq before st) #c
      App.Seal next data change in
  (| next, report, seen, step,
    (retained, Epoch.ApplicationStep model (B.as_seq before st) (Some (B.as_seq after st))
      certificate (Gate.Unchanged ())) |)

noextract let observe_response_close
    (aes:bool) (#now:nat) (#c:App.connection{c.socket.position == Hs.Driving /\
      App.action c == Driver.Respond /\ c.socket.drive.response_remaining == 0})
    (#trace:App.history now c) (prior:Streams.observed_history now c trace) (at:nat{now <= at})
    (live:Snapshot.iteration{Snapshot.agrees (Reactor.ApplicationHistory trace prior) live})
    (reply:Snapshot.reply_view{live.reply == Some reply /\ reply.close})
    (model:Trace.handshake_model{live.suite == Some model.suite})
    (before after:HS.mem) (st:stb{B.live before st /\ B.live after st})
    (out:ibuf{B.live after out /\ B.length out >= 24})
    (returned:U32.t)
    (written:nat{written == U32.v returned /\ (written == 0 \/ written == 24) /\
      Trace.application_state (B.as_seq before st) model /\
      alert_output before st 1uy 0uy (B.as_seq after out) written after})
  : GTot (next:App.connection{App.next c at (App.RetireAndClose (App.CloseOutput written)) == Some next} &
      report:Poll.retired_reply{Poll.retired_reply_matches live report /\
        report.retirement == Poll.RetiredClose (Some (S.slice (B.as_seq after out) 0 written))} &
      step:Reactor.transition at (Reactor.Established c) (Reactor.Established next){
        Poll.step_matches_close step report /\
        step == Reactor.ApplicationStep (App.RetireAndClose (App.CloseOutput written)) next
          (S.slice (B.as_seq after out) 0 written)} &
      (word:U32.t{word == returned /\ U32.v word == written} &
       Epoch.step_report aes (Reactor.ApplicationHistory trace prior) at step
        (Epoch.Application model (Some (B.as_seq before st))) (Epoch.Application model (Some (B.as_seq after st))))) =
  let observed = Reactor.ApplicationHistory trace prior in
  Snapshot.capture_agrees observed live;
  Poll.retirement_uses_a_complete_drained_reply (Reactor.Established c) observed live;
  Trace.certify_application_alert model (B.as_seq before st) (B.as_seq after st) 1uy 0uy (B.as_seq after out) written;
  let (| _, next, data, step, _ |) = Http.apply_local_close_report prior at live reply before after st model out written in
  let report:Poll.retired_reply = {
    Poll.consumed = reply.consumed;
    pending_request = live.request;
    sent_after = 0;
    reply_active = false;
    retirement = Poll.RetiredClose (Some data);
    completion = None;
  } in
  let change = Wake.report_local_close model (Reactor.pending_wire observed) before after st out written in
  let event = App.RetireAndClose (App.CloseOutput written) in
  let certificate : Wake.application_report model observed at (B.as_seq before st) step (Some (B.as_seq after st)) =
    Wake.RecordedApplication #model #now #(Reactor.Established c) #observed #at #(B.as_seq before st) #c
      event next data change in
  (| next, report, step, (| returned,
    Epoch.ApplicationStep model (B.as_seq before st) (Some (B.as_seq after st)) certificate (Gate.Unchanged ()) |) |)
