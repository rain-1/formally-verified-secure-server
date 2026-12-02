module Tls.ReceiveHistory

module U32 = FStar.UInt32

(* None represents a validation or I/O error. The other cases are the
   decoded dispositions at the Rust receive gate. *)
type receive_status = option (status:U32.t{U32.v status <= 2})

noextract
type receive_history : bool -> nat -> Type0 =
  | FreshConnection : receive_history true 0
  | ReceiveStep :
      #failures:nat ->
      prior:receive_history true failures ->
      rejected_authentication:bool ->
      result:receive_status{rejected_authentication ==> result == Some 1ul} ->
      receive_history (result = Some 0ul) (failures + (if rejected_authentication then 1 else 0))
  | ReceiveBlocked :
      #failures:nat ->
      prior:receive_history false failures ->
      receive_history false failures

let rec authentication_failure_budget (#accepts_input:bool) (#failures:nat)
    (history:receive_history accepts_input failures)
  : Lemma
      (ensures failures <= 1 /\ (accepts_input ==> failures == 0))
      (decreases history) =
  match history with
  | FreshConnection -> ()
  | ReceiveStep prior _ _ -> authentication_failure_budget prior
  | ReceiveBlocked prior -> authentication_failure_budget prior

(* Include each initialised receive gate, including gates on connections that
   have already been removed. The peak size of the live table is irrelevant. *)
noextract
type receive_histories : nat -> nat -> Type0 =
  | NoGate : receive_histories 0 0
  | AddGate :
      #gates:nat -> #count:nat -> #open_gate:bool -> #failed:nat ->
      other:receive_histories gates count ->
      gate:receive_history open_gate failed ->
      receive_histories (gates + 1) (count + failed)

let rec aggregate_authentication_failure_budget (#gates #failures:nat)
    (histories:receive_histories gates failures)
  : Lemma (ensures failures <= gates) (decreases histories) =
  match histories with
  | NoGate -> ()
  | AddGate other gate ->
      aggregate_authentication_failure_budget other;
      authentication_failure_budget gate
