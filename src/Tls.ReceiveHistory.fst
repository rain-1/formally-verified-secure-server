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
