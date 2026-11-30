module Tls.SocketIngress

module S = FStar.Seq
module U8 = FStar.UInt8

type wire = S.seq U8.t

#set-options "--fuel 1 --ifuel 1 --split_queries always --z3rlimit 100"

(* The indices record whether ingress is open, all bytes returned by
   successful reads, the prefix consumed by TLS, and the retained suffix. *)
noextract
type ingress_history (capacity:nat) : bool -> wire -> wire -> wire -> Type0 =
  | IngressStart : ingress_history capacity true S.empty S.empty S.empty
  | SocketRead :
      #received:wire -> #consumed:wire -> #pending:wire ->
      prior:ingress_history capacity true received consumed pending ->
      bytes:wire{0 < S.length bytes /\ S.length pending + S.length bytes <= capacity} ->
      ingress_history capacity true (S.append received bytes) consumed (S.append pending bytes)
  | SocketRetry :
      #received:wire -> #consumed:wire -> #pending:wire ->
      prior:ingress_history capacity true received consumed pending ->
      ingress_history capacity true received consumed pending
  | SocketStop :
      #received:wire -> #consumed:wire -> #pending:wire ->
      prior:ingress_history capacity true received consumed pending ->
      ingress_history capacity false received consumed pending
  | CoreInput :
      #received:wire -> #consumed:wire -> #pending:wire ->
      prior:ingress_history capacity true received consumed pending ->
      count:nat{count <= S.length pending} -> continues:bool ->
      ingress_history capacity continues received (S.append consumed (S.slice pending 0 count))
        (S.slice pending count (S.length pending))

let rec ingress_conserves_received_bytes (capacity:nat) (#accepting:bool) (#received #consumed #pending:wire)
    (history:ingress_history capacity accepting received consumed pending)
  : Lemma
      (ensures received == S.append consumed pending /\ S.length pending <= capacity)
      (decreases history) =
  match history with
  | IngressStart -> S.append_empty_l #U8.t S.empty
  | SocketRead #_ #_ #before #queued prior bytes ->
      ingress_conserves_received_bytes capacity prior;
      S.append_assoc before queued bytes;
      S.lemma_len_append queued bytes
  | SocketRetry prior -> ingress_conserves_received_bytes capacity prior
  | SocketStop prior -> ingress_conserves_received_bytes capacity prior
  | CoreInput #_ #_ #before #queued prior count _ ->
      ingress_conserves_received_bytes capacity prior;
      S.lemma_split queued count;
      S.append_assoc before (S.slice queued 0 count) (S.slice queued count (S.length queued))

let ingress_retains_exact_suffix (capacity:nat) (#accepting:bool) (#received #consumed #pending:wire)
    (history:ingress_history capacity accepting received consumed pending)
  : Lemma
      (ensures S.length consumed <= S.length received /\
        consumed == S.slice received 0 (S.length consumed) /\
        pending == S.slice received (S.length consumed) (S.length received)) =
  ingress_conserves_received_bytes capacity history;
  S.lemma_len_append consumed pending;
  S.append_slices consumed pending;
  S.lemma_eq_elim consumed (S.slice received 0 (S.length consumed));
  S.lemma_eq_elim pending (S.slice received (S.length consumed) (S.length received))

let matching_streams_have_same_pending_bytes (capacity:nat)
    (#left_open #right_open:bool) (#left_wire #left_consumed #left_pending:wire)
    (#right_wire #right_consumed #right_pending:wire)
    (left:ingress_history capacity left_open left_wire left_consumed left_pending)
    (right:ingress_history capacity right_open right_wire right_consumed right_pending)
  : Lemma
      (requires left_wire == right_wire /\ S.length left_consumed == S.length right_consumed)
      (ensures left_consumed == right_consumed /\ left_pending == right_pending) =
  ingress_retains_exact_suffix capacity left;
  ingress_retains_exact_suffix capacity right
