module Tls.SocketEgress

module S = FStar.Seq
module U8 = FStar.UInt8
module Ingress = Tls.SocketIngress

type wire = Ingress.wire

type write_phase =
  | Sending
  | Closing
  | Shutdown
  | Aborted

type writable_phase = phase:write_phase{phase == Sending \/ phase == Closing}

#set-options "--fuel 1 --ifuel 1 --split_queries always --z3rlimit 100"

(* Stage accepts a replacement only with an empty queue. A requested
   shutdown can take effect after all staged bytes have been written. *)
noextract
type egress_history (capacity:nat) : write_phase -> wire -> wire -> wire -> Type0 =
  | EgressStart : egress_history capacity Sending S.empty S.empty S.empty
  | Stage :
      #staged:wire -> #sent:wire ->
      prior:egress_history capacity Sending staged sent S.empty ->
      bytes:wire{S.length bytes <= capacity} -> terminal:bool ->
      egress_history capacity (if terminal then Closing else Sending) (S.append staged bytes) sent bytes
  | SocketWrite :
      #phase:writable_phase -> #staged:wire -> #sent:wire -> #pending:wire ->
      prior:egress_history capacity phase staged sent pending ->
      count:nat{0 < count /\ count <= S.length pending} ->
      egress_history capacity phase staged (S.append sent (S.slice pending 0 count))
        (S.slice pending count (S.length pending))
  | WriteRetry :
      #phase:writable_phase -> #staged:wire -> #sent:wire -> #pending:wire ->
      prior:egress_history capacity phase staged sent pending ->
      egress_history capacity phase staged sent pending
  | FinishShutdown :
      #staged:wire -> #sent:wire ->
      prior:egress_history capacity Closing staged sent S.empty ->
      egress_history capacity Shutdown staged sent S.empty
  | AbortWrite :
      #phase:writable_phase -> #staged:wire -> #sent:wire -> #pending:wire ->
      prior:egress_history capacity phase staged sent pending ->
      egress_history capacity Aborted staged sent pending

let rec egress_conserves_staged_bytes (capacity:nat) (#phase:write_phase) (#staged #sent #pending:wire)
    (history:egress_history capacity phase staged sent pending)
  : Lemma
      (ensures staged == S.append sent pending /\ S.length pending <= capacity /\
        (phase == Shutdown ==> staged == sent /\ S.length pending == 0))
      (decreases history) =
  match history with
  | EgressStart -> S.append_empty_l #U8.t S.empty
  | Stage #_ #_ #written prior _ _ ->
      egress_conserves_staged_bytes capacity prior;
      S.append_empty_r written
  | SocketWrite #_ #_ #_ #written #queued prior count ->
      egress_conserves_staged_bytes capacity prior;
      S.lemma_split queued count;
      S.append_assoc written (S.slice queued 0 count) (S.slice queued count (S.length queued))
  | WriteRetry prior -> egress_conserves_staged_bytes capacity prior
  | FinishShutdown #_ #_ #written prior ->
      egress_conserves_staged_bytes capacity prior;
      S.append_empty_r written
  | AbortWrite prior -> egress_conserves_staged_bytes capacity prior

(* The counters are the most recent staged length and the number of
   successful positive writes since that stage. *)
noextract let rec current_record_writes (capacity:nat) (#phase:write_phase) (#staged #sent #pending:wire)
    (history:egress_history capacity phase staged sent pending) : GTot (nat & nat)
    (decreases history) =
  match history with
  | EgressStart -> (0, 0)
  | Stage _ bytes _ -> (S.length bytes, 0)
  | SocketWrite prior _ ->
      let (length, writes) = current_record_writes capacity prior in
      (length, writes + 1)
  | WriteRetry prior -> current_record_writes capacity prior
  | FinishShutdown prior -> current_record_writes capacity prior
  | AbortWrite prior -> current_record_writes capacity prior

let rec positive_writes_bound_record_drain (capacity:nat) (#phase:write_phase) (#staged #sent #pending:wire)
    (history:egress_history capacity phase staged sent pending)
  : Lemma
      (ensures
        (let (length, writes) = current_record_writes capacity history in
         writes + S.length pending <= length /\ (length <= writes ==> pending == S.empty)))
      (decreases history) =
  (match history with
   | EgressStart -> ()
   | Stage _ _ _ -> ()
   | SocketWrite prior _ -> positive_writes_bound_record_drain capacity prior
   | WriteRetry prior -> positive_writes_bound_record_drain capacity prior
   | FinishShutdown prior -> positive_writes_bound_record_drain capacity prior
   | AbortWrite prior -> positive_writes_bound_record_drain capacity prior);
  S.lemma_empty pending
