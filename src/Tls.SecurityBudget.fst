module Tls.SecurityBudget

module Epoch = Tls.ConnectionEpoch
module Hs = Tls.HandshakeDriver
module List = FStar.List.Tot
module Poll = Tls.ReactorPoll
module PollTable = Tls.PollTable
module Process = Tls.PollEpoch
module Reactor = Tls.Reactor
module Seq = FStar.Seq
module Receive = Tls.ReceiveHistory
module U32 = FStar.UInt32
open Tls.HandshakeDriver
open Tls.ReactorSnapshot
open Tls.ReactorPoll
open Tls.PollTable
open Tls.SecurityTrace

#set-options "--fuel 1 --ifuel 1 --split_queries always --z3rlimit 200"

private let rec gate_was_opened (owner:endpoint) (events:list event) : Tot bool =
  match events with
  | [] -> false
  | ReceiveGateOpened opened :: rest -> opened = owner || gate_was_opened owner rest
  | _ :: rest -> gate_was_opened owner rest

private let rec spend_gate (owner:endpoint) (available:list endpoint)
  : Tot (left:option (list endpoint){
      match left with
      | None -> True
      | Some rest -> List.length rest + 1 == List.length available}) =
  match available with
  | [] -> None
  | gate :: rest ->
      if gate = owner then Some rest
      else
        match spend_gate owner rest with
        | None -> None
        | Some left -> Some (gate :: left)

noextract let accounts_for_gate (entry:event) : Tot bool =
  match entry with
  | ReceiveGateOpened _ | AuthenticationFailed _ -> true
  | _ -> false

(* Each gate has one prospective failed authentication. Removal from the live
   connection table does not free the run ID or create a new allowance. *)
noextract noeq type gate_accounting : list event -> list endpoint -> Type0 =
  | Initially : gate_accounting [] []
  | Open :
      #past:list event -> #available:list endpoint ->
      prior:gate_accounting past available ->
      owner:endpoint{not (gate_was_opened owner past)} ->
      gate_accounting (ReceiveGateOpened owner :: past) (owner :: available)
  | Reject :
      #past:list event -> #available:list endpoint ->
      prior:gate_accounting past available ->
      owner:endpoint ->
      remaining:list endpoint{spend_gate owner available == Some remaining} ->
      gate_accounting (AuthenticationFailed owner :: past) remaining
  | Other :
      #past:list event -> #available:list endpoint ->
      prior:gate_accounting past available ->
      entry:event{not (accounts_for_gate entry)} ->
      gate_accounting (entry :: past) available

noextract let rec gate_events (events:list event) : Tot (nat & nat) =
  match events with
  | [] -> (0, 0)
  | entry :: rest ->
      let (opened, rejected) = gate_events rest in
      match entry with
      | ReceiveGateOpened _ -> (opened + 1, rejected)
      | AuthenticationFailed _ -> (opened, rejected + 1)
      | _ -> (opened, rejected)

let rec accounted_rejections (#events:list event) (#available:list endpoint)
    (history:gate_accounting events available)
  : Lemma (ensures (let (opened, rejected) = gate_events events in
      rejected + List.length available == opened))
    (decreases history) =
  match history with
  | Initially -> ()
  | Open prior _ -> accounted_rejections prior
  | Reject #_ #previous prior owner remaining ->
      accounted_rejections prior;
      assert (List.length remaining + 1 == List.length previous)
  | Other prior entry ->
      accounted_rejections prior;
      (match entry with | ReceiveGateOpened _ | AuthenticationFailed _ -> assert False | _ -> ())

(* The certificate is accumulated newest first. The security predicates index
   the same events in chronological order. *)
noextract let run_counts (log:run) : Tot (nat & nat) =
  gate_events (List.rev (Seq.seq_to_list log))

let run_rejection_bound (log:run) (available:list endpoint)
    (history:gate_accounting (List.rev (Seq.seq_to_list log)) available)
  : Lemma (let (opened, rejected) = run_counts log in rejected <= opened) =
  accounted_rejections history

(* Take one exact epoch history per successful admission. A removed
   connection still contributes its history and a failed reservation can
   leave a gap in the admission IDs. *)
noextract noeq type server_run (aes:bool) = {
  id: pos;
  time: nat;
  state: Reactor.state;
  seen: Reactor.observations time state;
  history: Reactor.poll_history seen;
  final: Epoch.epoch;
  reports: Epoch.poll_reports aes history final;
}

noextract let connection_after_dispatch (aes:bool) (id:pos) (at:nat) (raw:U32.t)
    (old:option (PollTable.saved_connection aes){
      match old with | None -> True | Some before -> before.time <= at})
    (outcome:option Reactor.dispatch_outcome) (poll:PollTable.selected_poll aes at raw old outcome)
  : GTot (entry:option (server_run aes){
      match entry with
      | None -> None? old
      | Some saved ->
          saved.id == id /\ at <= saved.time /\
          (match old, outcome with
           | Some before, Some dispatch ->
               Reactor.retained_interest before.view.connection.registered dispatch == None ==>
                 (Reactor.socket saved.state).position == Hs.Removed
           | _, _ -> False)}) =
  match poll with
  | PollTable.Missing -> None
  | PollTable.Selected before dispatch _ completed ->
      let (| time, state, seen, actual, (| history, final, reports, _, retained |) |) = completed in
      assert (actual == dispatch);
      let interest = Reactor.retained_interest before.view.connection.registered actual in
      (match retained with
       | None -> assert ((Reactor.socket state).position == Hs.Removed)
       | Some view -> assert (interest == Some view.connection.registered));
      let entry:server_run aes = {id; time; state; seen; history; final; reports} in
      Some entry

(* Idle expiry and server stop also leave a final history for the gate. *)
noextract let connection_after_lifetime_event (aes:bool) (id:pos)
    (saved:PollTable.saved_connection aes) (at:nat{saved.time <= at}) (stop:bool)
  : GTot (entry:server_run aes{
      entry.id == id /\ entry.time == at /\ entry.final == saved.stage /\
      (Reactor.socket entry.state).position == Poll.lifetime_position saved.state at stop}) =
  let (| state, step, history, _, reports |) =
    Process.apply_lifetime_epoch aes saved.history saved.reports at saved.view.connection stop in
  let seen = Reactor.advance saved.observed at step in
  {id; time = at; state; seen; history; final = saved.stage; reports}

noextract noeq type server_runs (aes:bool) : nat -> nat -> Type u#1 =
  | NoServerRun : server_runs aes 0 0
  | AddServerRun :
      #last_id:nat -> #count:nat ->
      previous:server_runs aes last_id count ->
      connection:server_run aes{last_id < connection.id} ->
      server_runs aes connection.id (count + 1)

noextract let rec server_run_rejection_counts (aes:bool) (#last_id #opened:nat)
    (runs:server_runs aes last_id opened)
  : GTot (rejected:nat{rejected <= opened} & Receive.receive_histories opened rejected)
    (decreases runs) =
  match runs with
  | NoServerRun -> (| 0, Receive.NoGate |)
  | AddServerRun previous connection ->
      let (| earlier, histories |) = server_run_rejection_counts aes previous in
      let (| rejected, gate |) = Epoch.receive_history_at_poll_boundary aes connection.history connection.reports in
      let combined = Receive.AddGate histories gate in
      Receive.aggregate_authentication_failure_budget combined;
      (| earlier + rejected, combined |)
