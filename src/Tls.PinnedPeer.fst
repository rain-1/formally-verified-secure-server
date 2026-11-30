module Tls.PinnedPeer

module S = FStar.Seq
module P256 = Spec.P256
module Spec = Tls.Spec
module Trace = Tls.Trace
module Frame = Tls.PeerFinished
module Leaf = Tls.X509Leaf
module Signature = Tls.PeerCertificate
module Credential = Tls.PeerCredential

#set-options "--fuel 1 --ifuel 1 --split_queries always --z3rlimit 400"

(* Trust is provisioned out of band for one server identity. Times use
   the same caller-supplied units and the configured end is exclusive. *)
type reference_identity = name:Spec.bytes{0 < S.length name}

type server_certificate_pin = {
  identity: reference_identity;
  leaf_der: certificate:Frame.transcript{0 < S.length certificate};
  valid_from: nat;
  valid_until: stop:nat{valid_from < stop};
}

noextract let pinned_leaf_matches (pin:server_certificate_pin) (reference:reference_identity)
    (now:nat) (entries:Frame.transcript) : prop =
  pin.identity == reference /\ pin.valid_from <= now /\ now < pin.valid_until /\
  Leaf.first_certificate_entry entries == Some pin.leaf_der

noextract let policy_for_pin (pin:server_certificate_pin) (reference:reference_identity)
    (now:nat) : Credential.certificate_policy =
  fun entries _ ->
    if S.eq pin.identity reference && pin.valid_from <= now && now < pin.valid_until then
      match Leaf.first_certificate_entry entries with
      | None -> false
      | Some leaf -> S.eq leaf pin.leaf_der
    else false

let policy_for_pin_exact (pin:server_certificate_pin) (reference:reference_identity)
    (now:nat) (entries:Frame.transcript) (point:Signature.public_point)
  : Lemma (policy_for_pin pin reference now entries point <==>
      pinned_leaf_matches pin reference now entries) =
  match Leaf.first_certificate_entry entries with
  | None -> ()
  | Some _ -> ()

let peer_finished_requires_pinned_leaf (suite:Trace.negotiated_suite) (scalar:Trace.traffic_secret)
    (client:Spec.bytes{S.length client <= 4100}) (wire:Spec.bytes)
    (pin:server_certificate_pin) (reference:reference_identity) (now:nat)
    (finished:Spec.bytes{S.length finished = 58})
  : Lemma
      (requires Trace.peer_finished_with_authorized_certificate suite scalar client wire
        (policy_for_pin pin reference now) == Some finished)
      (ensures exists (transcript entries:Frame.transcript) (point:Signature.public_point).
        Trace.peer_open_server_transcript suite scalar client wire == Some transcript /\
        Trace.peer_certificate_entries client wire transcript == Some entries /\
        pinned_leaf_matches pin reference now entries /\
        Credential.authorizes_leaf_key (policy_for_pin pin reference now) entries point /\
        Trace.peer_server_finished_matches scalar client wire transcript /\
        Trace.peer_checks_certificate_verify point client wire transcript) =
  let policy = policy_for_pin pin reference now in
  Trace.peer_finished_requires_authorized_certificate suite scalar client wire policy finished;
  FStar.Classical.forall_intro (fun entries ->
    FStar.Classical.forall_intro (fun point ->
      policy_for_pin_exact pin reference now entries point))

private let pinned_startup_is_authorized (pin:server_certificate_pin)
    (reference:reference_identity) (now:nat) (chain:Frame.transcript) (key:Trace.traffic_secret)
  : Lemma
      (requires pinned_leaf_matches pin reference now chain /\
        (match Leaf.leaf_p256_point chain with
        | None -> False
        | Some encoded -> Tls.Credentials.matches_p256 key encoded))
      (ensures Credential.policy_accepts_startup_credential (policy_for_pin pin reference now) chain key) =
  match Leaf.leaf_p256_point chain, P256.secret_to_public (Spec.lift key) with
  | Some _, Some raw -> policy_for_pin_exact pin reference now chain (Spec.unlift raw)
  | _ -> ()

let honest_pinned_peer_finishes
    (client:Spec.bytes{4 <= S.length client /\ S.length client <= 4100})
    (scalar:Trace.traffic_secret) (aes:bool) (chain:Spec.bytes{S.length chain <= 12000})
    (key:Trace.traffic_secret) (rnd:Spec.bytes{S.length rnd = 96}) (model:Trace.handshake_model)
    (pin:server_certificate_pin) (reference:reference_identity) (now:nat)
  : Lemma
      (requires Trace.modeled_handshake client aes chain key rnd == Some model /\
        Tls.Server.selected_peer_share (S.slice client 4 (S.length client)) == Some (Spec.x25519_public scalar) /\
        (match Leaf.leaf_p256_point chain with
        | None -> False
        | Some encoded -> Tls.Credentials.matches_p256 key encoded) /\
        pinned_leaf_matches pin reference now chain)
      (ensures (match Trace.peer_finished_with_authorized_certificate model.suite scalar client
                       model.server_wire (policy_for_pin pin reference now) with
        | None -> False
        | Some finished -> Trace.modeled_client_finished model finished)) =
  pinned_startup_is_authorized pin reference now chain key;
  Trace.honest_peer_finished_with_authorized_credential client scalar aes chain key rnd model
    (policy_for_pin pin reference now)
