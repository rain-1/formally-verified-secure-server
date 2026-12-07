module Tls.SecurityProjection

module Accept = Tls.AcceptWake
module Abi = Tls.ReceiveAbi
module App = Tls.ApplicationDriver
module AppBytes = Tls.ApplicationBytes
module B = LowStar.Buffer
module Driver = Tls.DriverProgress
module Epoch = Tls.ConnectionEpoch
module Gate = Tls.ReceiveGateEpoch
module Hs = Tls.HandshakeDriver
module HsBytes = Tls.HandshakeBytes
module HsWake = Tls.HandshakeWake
module Hybrid = Tls.PqcReceive
module List = FStar.List.Tot
module Reactor = Tls.Reactor
module Seq = FStar.Seq
module Sequence = Tls.Sequence
module Spec = Tls.Spec
module State = Tls.State
module TLS = Tls.Trace
module U32 = FStar.UInt32
module Wake = Tls.WakeEpoch
open Tls.HandshakeDriver
open Tls.SecurityTrace

#set-options "--fuel 2 --ifuel 1 --split_queries always --z3rlimit 250"

let belongs_to_server (id:pos) (entry:event) : Tot bool =
  match entry with
  | ServerFlightSealed owner _ | ServerEstablished owner _ -> owner = id
  | ApplicationSealed owner _ | ApplicationDelivered owner _ | ApplicationSent owner _
  | ReceiveGateOpened owner | AuthenticationFailed owner
  | Wire (NetworkRead owner _) | Wire (NetworkWrite owner _) | Wire (ConnectionClosed owner) ->
      owner = ServerRun id
  | ClientAccepted _ _ | ServerKeyRevealed _ | SessionSecretsRevealed _ -> false

noextract type server_events (id:pos) = entries:list event{List.for_all (belongs_to_server id) entries}

private let owned_observation (id:pos) (entry:option event) : Tot bool =
  match entry with | Some event -> belongs_to_server id event | None -> true

private let rec append_owned (id:pos) (prefix suffix:server_events id)
  : Tot (entries:server_events id{entries == List.append prefix suffix}) =
  match prefix with
  | [] -> suffix
  | entry :: rest -> entry :: append_owned id rest suffix

noextract let matches_delivery (model:TLS.handshake_model) (channel:session) (native:State.state_bytes)
    (pending payload:Spec.bytes) (consumed:nat) (record:protected_record) : prop =
  consumed <= Seq.length pending /\
  record.position.channel == channel /\ record.position.direction == TLS.ClientToServer /\
  record.position.number == Sequence.sequence_value (TLS.client_sequence native) /\
  record.ciphertext == Seq.slice pending 0 consumed /\ exact_record record.ciphertext /\
  record.content == payload /\
  TLS.modeled_client_application_at model (TLS.client_sequence native) record.ciphertext payload

noextract let matches_seal (model:TLS.handshake_model) (channel:session)
    (native:State.state_bytes) (wire:Spec.bytes) (record:protected_record) : prop =
  record.position.channel == channel /\ record.position.direction == TLS.ServerToClient /\
  record.position.number == Sequence.sequence_value (TLS.server_sequence native) /\
  record.ciphertext == wire /\ exact_record record.ciphertext /\
  application_decodes_at model.suite model.server_application (TLS.server_sequence native) wire record.content

noextract let application_observation (id:pos) (model:TLS.handshake_model) (channel:session)
    (native:State.state_bytes) (#start:nat) (#before:Reactor.state)
    (prior:Reactor.observations start before) (#at:nat) (#after:Reactor.state)
    (step:Reactor.transition at before after) (observation:option event) : prop =
  match step with
  | Reactor.ApplicationStep (App.Input (App.Delivered consumed _) _) _ data ->
      exists (record:protected_record).
        observation == Some (ApplicationDelivered (ServerRun id) record) /\
        matches_delivery model channel native (Reactor.pending_wire prior) data consumed record
  | Reactor.ApplicationStep App.Seal _ data ->
      exists (record:protected_record).
        observation == Some (ApplicationSealed (ServerRun id) record) /\
        matches_seal model channel native data record
  | _ -> observation == None

(* An empty authenticated record still delivers a record. Framing, alerts,
   and failures contribute no application record. *)
noextract let project_application_action (id:pos) (model:TLS.handshake_model)
    (channel:session{server_accepts channel model}) (native:State.state_bytes)
    (#start:nat) (#before:Reactor.state) (prior:Reactor.observations start before)
    (at:nat{start <= at}) (#after:Reactor.state) (step:Reactor.transition at before after)
    (#next:option State.state_bytes) (report:Wake.application_report model prior at native step next)
  : GTot (observation:option event{
      application_observation id model channel native prior step observation /\ owned_observation id observation}) =
  let Wake.RecordedApplication action _ data change = report in
  let pending = Reactor.pending_wire prior in
  match change with
  | Wake.Delivered _ ->
      (match action with
       | App.Input (App.Delivered consumed _) _ ->
           let record = project_client_application model channel (TLS.client_sequence native) pending data consumed in
           let observation = Some (ApplicationDelivered (ServerRun id) record) in
           FStar.Classical.exists_intro (fun r -> observation == Some (ApplicationDelivered (ServerRun id) r) /\
             matches_delivery model channel native pending data consumed r) record;
           observation
       | _ -> assert False; FStar.Pervasives.false_elim ())
  | Wake.Sealed plain _ ->
      let record = project_server_application model channel (TLS.server_sequence native) plain data in
      let observation = Some (ApplicationSealed (ServerRun id) record) in
      FStar.Classical.exists_intro (fun r -> observation == Some (ApplicationSealed (ServerRun id) r) /\
        matches_seal model channel native data r) record;
      observation
  | Wake.Framed _ | Wake.Alerted _ _ _ _ _ | Wake.Removed _ -> None

noextract noeq type server_session : Epoch.epoch -> Type0 =
  | BeforeFlight : #native:State.state_bytes -> server_session (Epoch.Initial native)
  | WaitingForFinished :
      #model:TLS.handshake_model -> #native:State.state_bytes ->
      exchange:handshake{server_flight_agrees exchange model} ->
      server_session (Epoch.Waiting model native)
  | Connected :
      #model:TLS.handshake_model -> #native:option State.state_bytes ->
      channel:session{server_accepts channel model} -> server_session (Epoch.Application model native)
  | HandshakeStopped :
      #model:option TLS.handshake_model -> server_session (Epoch.HandshakeStopped model)

private noextract let seal_observation_matches (id:pos) (#at:nat)
    (#before #after:Reactor.state) (step:Reactor.transition at before after)
    (observation:option event) : prop =
  match step with
  | Reactor.ApplicationStep App.Seal _ data ->
      (match observation with
       | Some (ApplicationSealed (ServerRun owner) record) ->
           owner == id /\ record.position.direction == TLS.ServerToClient /\
           record.ciphertext == data /\ 0 < Seq.length data
       | _ -> False)
  | _ -> (match observation with | Some (ApplicationSealed _ _) -> False | _ -> True)

private noextract let project_protocol_action (aes:bool) (id:pos)
    (#start:nat) (#before:Reactor.state) (prior:Reactor.observations start before)
    (at:nat{start <= at}) (#after:Reactor.state) (step:Reactor.transition at before after)
    (#old #next:Epoch.epoch) (checked:Epoch.invariant aes prior old)
    (session_before:server_session old) (report:Epoch.step_report aes prior at step old next)
  : GTot (session_after:server_session next &
      observation:option event{seal_observation_matches id step observation /\ owned_observation id observation}) =
  match report with
  | Epoch.InitialFrame native _ -> (| BeforeFlight #native, None |)
  | Epoch.IncompleteHello _ post state _ -> (| BeforeFlight #(B.as_seq post state), None |)
  | Epoch.FirstFlight pre post state transcript chain key rng wire out res length model ->
      let Epoch.BeforeFlight previous = checked in
      Accept.initial_history_keeps_state aes previous;
      assert ((B.get pre state (U32.v State.o_aesok) = 1uy) == aes);
      let (| derived, exchange |) = project_reported_server_flight pre post state transcript chain key rng wire out res length in
      assert (model == derived);
      (| WaitingForFinished #model #(B.as_seq post state) exchange, Some (ServerFlightSealed id exchange) |)
  | Epoch.HybridFirstFlight call model ->
      let derived = Hybrid.server_flight_model call in
      assert (derived == model);
      let signing_key = B.as_seq call.Abi.before call.Abi.key in
      let Some public = Spec.P256.secret_to_public (Spec.lift signing_key) in
      Tls.Credentials.lift_unlift public;
      let exchange : handshake = {
        client_hello = Hybrid.received_client_hello call;
        server_transcript = model.server_transcript;
        server_flight = model.server_wire;
        suite = model.suite;
        server_key = Spec.unlift public;
      } in
      (| WaitingForFinished #model #(B.as_seq call.Abi.after call.Abi.state) exchange,
         Some (ServerFlightSealed id exchange) |)
  | Epoch.WaitingFrame model native _ ->
      let WaitingForFinished exchange = session_before in
      (| WaitingForFinished #model #native exchange, None |)
  | Epoch.WaitingInput model _ post state _ ->
      let WaitingForFinished exchange = session_before in
      (| WaitingForFinished #model #(B.as_seq post state) exchange, None |)
  | Epoch.Finished model pre post state res length ->
      let Epoch.AfterFlight _ _ = checked in
      let WaitingForFinished exchange = session_before in
      let _ = HsWake.finish_waiting_step model prior at pre post state res length step in
      let accepted = project_server_acceptance model exchange (Reactor.pending_wire prior) (5 + length) in
      (| Connected #model #(Some (B.as_seq post state)) accepted, Some (ServerEstablished id accepted) |)
  | Epoch.ApplicationStep model native next_native application _ ->
      let Connected channel = session_before in
      let observed = project_application_action id model channel native prior at step application in
      (| Connected #model #next_native channel, observed |)
  | Epoch.StopHandshake old _ _ -> (| HandshakeStopped #(Epoch.handshake_model old), None |)
  | Epoch.StoppedTransport model _ -> (| HandshakeStopped #model, None |)

(* Positive writes store their count in the transition. The transferred
   bytes come from the earlier queue, rather than the transition payload. *)
noextract let project_positive_write (#start:nat) (#before:Reactor.state)
    (prior:Reactor.observations start before) (at:nat{start <= at}) (#after:Reactor.state)
    (count:pos{count <= Seq.length (Reactor.queued_wire prior)}) (registered:bool)
    (step:Reactor.transition at before after{
      Reactor.transport_event step == Some (Hs.SocketWrite (Hs.Transferred count) registered) /\
      (Reactor.socket after).position <> Hs.Removed})
  : GTot (written:Spec.bytes{
      written == Seq.slice (Reactor.queued_wire prior) 0 count /\
      Reactor.written_wire (Reactor.advance prior at step) == Seq.append (Reactor.written_wire prior) written /\
      Reactor.queued_wire (Reactor.advance prior at step) ==
        Seq.slice (Reactor.queued_wire prior) count (Seq.length (Reactor.queued_wire prior))}) =
  let offered = Reactor.queued_wire prior in
  let written = Seq.slice offered 0 count in
  match step with
  | Reactor.HandshakeStep (Hs.SocketWrite (Hs.Transferred _) _) next observed ->
      let Reactor.HandshakeHistory _ history = prior in
      Seq.lemma_empty observed;
      assert (next.position <> Hs.Application);
      let _ = HsBytes.observe_socket_write history at offered count registered next in
      written
  | Reactor.ApplicationStep (App.Transport (Hs.SocketWrite (Hs.Transferred _) _)) next observed ->
      let Reactor.ApplicationHistory _ history = prior in
      Seq.lemma_empty observed;
      let _ = AppBytes.observe_socket_write history at offered count registered next in
      written
  | _ -> assert False; FStar.Pervasives.false_elim ()

noextract noeq type staged_application (#at:nat) (#c:Reactor.state)
    (seen:Reactor.observations at c) = {
  record: outgoing:protected_record{outgoing.position.direction == TLS.ServerToClient};
  preceding: Spec.bytes;
  queued: proof:unit{Reactor.Established? c /\ Seq.length (Reactor.queued_wire seen) > 0 /\
    Seq.append (Reactor.written_wire seen) (Reactor.queued_wire seen) == Seq.append preceding record.ciphertext};
}

#push-options "--fuel 4 --split_queries always --z3rlimit 300"
private noextract let remember_sealed_application (#start:nat) (#before:Reactor.state)
    (prior:Reactor.observations start before) (at:nat{start <= at}) (#after:Reactor.state)
    (step:Reactor.transition at before after{
      match step with | Reactor.ApplicationStep App.Seal _ _ -> True | _ -> False})
    (record:protected_record{record.position.direction == TLS.ServerToClient /\
      record.ciphertext == Reactor.observation_bytes step /\ 0 < Seq.length record.ciphertext})
  : GTot (staged_application (Reactor.advance prior at step)) =
  let Reactor.ApplicationStep App.Seal _ _ = step in
  let Reactor.ApplicationHistory _ _ = prior in
  {record; preceding = Reactor.written_wire prior; queued = ()}

private let positive_write_event (ev:option Hs.event) : Tot bool =
  match ev with | Some (Hs.SocketWrite (Hs.Transferred _) _) -> true | _ -> false

private let queued_record_frames (#start:nat) (#before:Reactor.state)
    (prior:Reactor.observations start before) (at:nat{start <= at}) (#after:Reactor.state)
    (step:Reactor.transition at before after)
  : Lemma (requires Reactor.Established? before /\ 0 < Seq.length (Reactor.queued_wire prior) /\
        not (positive_write_event (Reactor.transport_event step)))
      (ensures Reactor.Established? after /\
        Reactor.queued_wire (Reactor.advance prior at step) == Reactor.queued_wire prior /\
        Reactor.written_wire (Reactor.advance prior at step) == Reactor.written_wire prior) =
  let Reactor.ApplicationHistory _ _ = prior in
  match step with
  | Reactor.ApplicationStep (App.Transport event) _ _ ->
      (match event with
       | Hs.SocketReady _ _ | Hs.SocketWrite Hs.Retry _ | Hs.SocketWrite Hs.IoFailed _ | Hs.Sweep | Hs.StopServer -> ()
       | _ -> assert False)
  | _ -> assert False
#pop-options

private noextract let write_staged_application (owner:endpoint)
    (#start:nat) (#before:Reactor.state) (prior:Reactor.observations start before)
    (at:nat{start <= at}) (#after:Reactor.state)
    (count:pos{count <= Seq.length (Reactor.queued_wire prior)}) (registered:bool)
    (step:Reactor.transition at before after{
      Reactor.transport_event step == Some (Hs.SocketWrite (Hs.Transferred count) registered) /\
      (Reactor.socket after).position <> Hs.Removed})
    (staged:staged_application prior)
  : GTot (remaining:option (staged_application (Reactor.advance prior at step)) &
      completed:option event{
        if count = Seq.length (Reactor.queued_wire prior)
        then remaining == None /\ completed == Some (ApplicationSent owner staged.record) /\
          Reactor.written_wire (Reactor.advance prior at step) == Seq.append staged.preceding staged.record.ciphertext
        else Some? remaining /\ completed == None}) =
  let offered = Reactor.queued_wire prior in
  let transferred = project_positive_write prior at count registered step in
  let rest = Seq.slice offered count (Seq.length offered) in
  let advanced = Reactor.advance prior at step in
  Seq.lemma_len_slice offered count (Seq.length offered);
  Seq.lemma_split offered count;
  Seq.append_assoc (Reactor.written_wire prior) transferred rest;
  if count = Seq.length offered then (
    Seq.lemma_empty rest;
    Seq.append_empty_r (Reactor.written_wire advanced);
    (| None, Some (ApplicationSent owner staged.record) |)
  ) else (
    let Reactor.ApplicationStep _ _ _ = step in
    (| Some {record = staged.record; preceding = staged.preceding; queued = ()}, None |))

#push-options "--fuel 4 --split_queries always --z3rlimit 250"
private let accepted_write_fits (#at:nat) (#before #after:Reactor.state)
    (step:Reactor.transition at before after) (count:pos) (registered:bool)
  : Lemma (requires Reactor.transport_event step == Some (Hs.SocketWrite (Hs.Transferred count) registered) /\
        (Reactor.socket after).position <> Hs.Removed)
      (ensures count <= (Reactor.socket before).drive.output_pending) =
  match step with
  | Reactor.HandshakeStep (Hs.SocketWrite (Hs.Transferred _) _) _ _
  | Reactor.ApplicationStep (App.Transport (Hs.SocketWrite (Hs.Transferred _) _)) _ _ -> ()
  | _ -> assert False
#pop-options

private noextract let advance_staged_application (id:pos) (#start:nat) (#before:Reactor.state)
    (prior:Reactor.observations start before) (at:nat{start <= at}) (#after:Reactor.state)
    (step:Reactor.transition at before after)
    (protocol:option event{seal_observation_matches id step protocol})
    (pending:option (staged_application prior))
  : GTot (remaining:option (staged_application (Reactor.advance prior at step)) &
      completed:option event{owned_observation id completed}) =
  match protocol with
  | Some (ApplicationSealed _ record) ->
      (| Some (remember_sealed_application prior at step record), None |)
  | _ ->
      match pending with
      | None -> (| None, None |)
      | Some staged ->
          if (Reactor.socket after).position = Hs.Removed then (| None, None |)
          else match Reactor.transport_event step with
          | Some (Hs.SocketWrite (Hs.Transferred count) registered) ->
              accepted_write_fits step count registered;
              let (| remaining, completed |) = write_staged_application (ServerRun id) prior at count registered step staged in
              (| remaining, completed |)
          | _ ->
              queued_record_frames prior at step;
              (| Some {record = staged.record; preceding = staged.preceding; queued = ()}, None |)

private noextract let transport_observation (id:pos) (#start:nat)
    (#before:Reactor.state) (prior:Reactor.observations start before)
    (at:nat{start <= at}) (#after:Reactor.state) (step:Reactor.transition at before after)
  : GTot (observed:option event{owned_observation id observed}) =
  let owner = ServerRun id in
  match Reactor.transport_event step with
  | Some (Hs.SocketReady _ (Hs.Transferred _)) ->
      let received = Reactor.observation_bytes step in
      if Seq.length received > 0 then Some (Wire (NetworkRead owner received)) else None
  | Some (Hs.SocketWrite (Hs.Transferred count) registered) ->
      let offered = Reactor.queued_wire prior in
      if count <= Seq.length offered && (Reactor.socket after).position <> Hs.Removed then
        Some (Wire (NetworkWrite owner (project_positive_write prior at count registered step)))
      else None
  | _ -> None

private let one_event (id:pos) (observed:option event{owned_observation id observed}) : Tot (server_events id) =
  match observed with | Some entry -> [entry] | None -> []

private noextract let project_step (aes:bool) (id:pos)
    (#start:nat) (#before:Reactor.state) (prior:Reactor.observations start before)
    (at:nat{start <= at}) (#after:Reactor.state) (step:Reactor.transition at before after)
    (#old #next:Epoch.epoch) (checked:Epoch.invariant aes prior old)
    (session_before:server_session old) (pending:option (staged_application prior))
    (report:Epoch.step_report aes prior at step old next)
  : GTot (session_after:server_session next &
      next_invariant:Epoch.invariant aes (Reactor.advance prior at step) next &
      remaining:option (staged_application (Reactor.advance prior at step)) & server_events id) =
  let owner = ServerRun id in
  let (| session_after, protocol |) = project_protocol_action aes id prior at step checked session_before report in
  let (| remaining, completed |) = advance_staged_application id prior at step protocol pending in
  let checked = Epoch.check_step aes prior at step checked report in
  let gate = Epoch.receive_effect aes prior at step report in
  let failure : server_events id = if Gate.rejected_authentication gate then [AuthenticationFailed owner] else [] in
  let closed : server_events id =
    if (Reactor.socket before).position <> Hs.Removed && (Reactor.socket after).position = Hs.Removed then
      [Wire (ConnectionClosed owner)]
    else [] in
  let events = append_owned id (one_event id (transport_observation id prior at step))
    (append_owned id (one_event id protocol)
      (append_owned id (one_event id completed) (append_owned id failure closed))) in
  (| session_after, checked, remaining, events |)

private noextract let rec project_wake (aes:bool) (id:pos)
    (#start:nat) (#before:Reactor.state) (#prior:Reactor.observations start before)
    (#end_time:nat) (#after:Reactor.state) (#seen:Reactor.observations end_time after)
    (wake:Reactor.wake_steps prior end_time after seen) (#initial #final:Epoch.epoch)
    (checked:Epoch.invariant aes prior initial) (session_before:server_session initial)
    (pending:option (staged_application prior))
    (reports:Epoch.wake_reports aes wake initial final)
  : GTot (session_after:server_session final & final_invariant:Epoch.invariant aes seen final &
      remaining:option (staged_application seen) & server_events id)
    (decreases reports) =
  match reports with
  | Epoch.Parked _ _ -> (| session_before, checked, pending, [] |)
  | Epoch.Continue at _ step report tail remaining ->
      let (| middle, entered, staged, first |) = project_step aes id prior at step checked session_before pending report in
      let (| session_after, checked, pending, rest |) = project_wake aes id tail entered middle staged remaining in
      (| session_after, checked, pending, append_owned id first rest |)

noextract type server_projection (aes:bool) (id:pos) (#at:nat) (#state:Reactor.state)
    (seen:Reactor.observations at state) (stage:Epoch.epoch) =
  (session:server_session stage & checked:Epoch.invariant aes seen stage &
    pending:option (staged_application seen) & server_events id)

noextract let projection_events (#aes:bool) (#id:pos) (#at:nat) (#state:Reactor.state)
    (#seen:Reactor.observations at state) (#stage:Epoch.epoch)
    (value:server_projection aes id seen stage) : GTot (server_events id) =
  let (| _, _, _, events |) = value in
  events

private noextract let prepend_events (#aes:bool) (#id:pos) (#at:nat) (#state:Reactor.state)
    (#seen:Reactor.observations at state) (#stage:Epoch.epoch)
    (prefix:server_events id) (suffix:server_projection aes id seen stage) : GTot (server_projection aes id seen stage) =
  let (| session, checked, pending, events |) = suffix in
  (| session, checked, pending, append_owned id prefix events |)

private noextract let project_poll_suffix (aes:bool) (id:pos)
    (#start:nat) (#before:Reactor.state) (prior:Reactor.observations start before)
    (at:nat{start <= at}) (#resumed:Reactor.state) (first:Reactor.transition at before resumed)
    (#initial #middle:Epoch.epoch) (notification:Epoch.step_report aes prior at first initial middle)
    (#end_time:nat) (#after:Reactor.state) (#seen:Reactor.observations end_time after)
    (wake:Reactor.wake_steps (Reactor.advance prior at first) end_time after seen)
    (#final:Epoch.epoch) (reports:Epoch.wake_reports aes wake middle final)
    (checkpoint:server_projection aes id prior initial)
  : GTot (server_projection aes id seen final) =
  let (| session_before, checked, pending, _ |) = checkpoint in
  let (| middle, entered, staged, beginning |) =
    project_step aes id prior at first checked session_before pending notification in
  let (| session_after, checked, pending, actions |) = project_wake aes id wake entered middle staged reports in
  (| session_after, checked, pending, append_owned id beginning actions |)

(* Replay one admitted connection using exactly the reports that advance its
   reactor and native state. The append order is the order of the poll steps. *)
noextract let rec project_server_history (aes:bool) (id:pos) (#at:nat) (#state:Reactor.state)
    (#seen:Reactor.observations at state) (history:Reactor.poll_history seen)
    (#final:Epoch.epoch) (reports:Epoch.poll_reports aes history final)
  : GTot (server_projection aes id seen final) (decreases reports) =
  match reports with
  | Epoch.Accepted accepted ->
      let checked = Epoch.check_poll_history aes history reports in
      (| BeforeFlight #(State.initial_state (if aes then 1uy else 0uy)), checked, None,
        [ReceiveGateOpened (ServerRun id)] |)
  | Epoch.Polled #_ #_ #_ #prior earlier prior_reports at first notification wake remaining ->
      let checkpoint = project_server_history aes id earlier prior_reports in
      prepend_events (projection_events checkpoint)
        (project_poll_suffix aes id prior at first notification wake remaining checkpoint)

(* A caller which saved the earlier projection can project only the appended
   notification and wake. It obtains the same checkpoint and event prefix as
   full replay, including an application record pending a later write. *)
#push-options "--fuel 3 --ifuel 1"
noextract let extend_server_projection (aes:bool) (id:pos)
    (#start:nat) (#before:Reactor.state{not (Reactor.driving before)})
    (#prior:Reactor.observations start before) (history:Reactor.poll_history prior)
    (#initial:Epoch.epoch) (earlier:Epoch.poll_reports aes history initial)
    (checkpoint:server_projection aes id prior initial{
      checkpoint == project_server_history aes id history earlier})
    (at:nat{start <= at}) (#resumed:Reactor.state)
    (first:Reactor.transition at before resumed{
      match Reactor.transport_event first with | Some observed -> Epoch.notification observed | None -> false})
    (#middle:Epoch.epoch) (notification:Epoch.step_report aes prior at first initial middle)
    (#end_time:nat) (#after:Reactor.state{not (Reactor.driving after)})
    (#seen:Reactor.observations end_time after)
    (wake:Reactor.wake_steps (Reactor.advance prior at first) end_time after seen)
    (#final:Epoch.epoch) (reports:Epoch.wake_reports aes wake middle final)
  : GTot (delta:server_events id & updated:server_projection aes id seen final{
      updated == project_server_history aes id (Reactor.Poll history at first wake)
        (Epoch.Polled history earlier at first notification wake reports) /\
      projection_events updated == List.append (projection_events checkpoint) delta}) =
  let suffix = project_poll_suffix aes id prior at first notification wake reports checkpoint in
  (| projection_events suffix, prepend_events (projection_events checkpoint) suffix |)
#pop-options
