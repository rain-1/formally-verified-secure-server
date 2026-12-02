module Tls.CaPeer

module S = FStar.Seq
module Spec = Tls.Spec
module Frame = Tls.PeerFinished
module Peer = Tls.PeerCertificate
module Leaf = Tls.X509Leaf
module Credential = Tls.PeerCredential
module Signature = Tls.X509Signature
module Validity = Tls.X509Validity
module Identity = Tls.X509Identity
module Path = Tls.X509Path
module Trace = Tls.Trace

#set-options "--fuel 1 --ifuel 1 --split_queries always --z3rlimit 450"

type trust_anchor = {
  subject_der: Frame.transcript;
  public_key: Peer.public_point;
}

type revocation_status =
  | Good
  | Revoked
  | Unknown

(* The caller supplies authenticated status for the exact signed certificate,
   its verified issuer key, and the requested validation time. *)
noextract type revocation_lookup =
  Frame.transcript -> Peer.public_point -> Validity.utc_time -> GTot revocation_status

noextract let rec path_status_good (lookup:revocation_lookup) (now:Validity.utc_time)
    (#anchor:Peer.public_point) (#path:list Leaf.certificate_entry)
    (signed:Signature.path_signatures anchor path)
  : GTot bool (decreases path) =
  match signed with
  | Signature.SignedByAnchor last -> lookup last.Leaf.certificate anchor now = Good
  | Signature.SignedByNext first _ _ point remaining ->
      lookup first.Leaf.certificate point now = Good && path_status_good lookup now remaining

noextract let leaf_matches_public_key (path:list Leaf.certificate_entry) (point:Peer.public_point)
  : GTot bool =
  match path with
  | [] -> false
  | leaf :: _ ->
      match Leaf.certificate_p256_point leaf.Leaf.certificate with
      | None -> false
      | Some encoded ->
          match Credential.decode_leaf_point encoded with
          | None -> false
          | Some decoded -> S.eq decoded point

noextract let policy_for_ca (anchor:trust_anchor) (reference:Identity.reference_identity)
    (now:Validity.utc_time) (lookup:revocation_lookup) : Credential.certificate_policy =
  fun entries point ->
    match Path.check_path_and_server_identity entries anchor.public_key anchor.subject_der now reference with
    | None -> false
    | Some (| path, (signatures, _) |) ->
        leaf_matches_public_key path point && path_status_good lookup now signatures

let ca_policy_requires_checked_path (anchor:trust_anchor) (reference:Identity.reference_identity)
    (now:Validity.utc_time) (lookup:revocation_lookup) (entries:Frame.transcript) (point:Peer.public_point)
  : Lemma
      (requires policy_for_ca anchor reference now lookup entries point)
      (ensures (
        match Path.check_path_and_server_identity entries anchor.public_key anchor.subject_der now reference with
        | None -> False
        | Some (| path, (signatures, _) |) ->
            leaf_matches_public_key path point /\ path_status_good lookup now signatures)) =
  match Path.check_path_and_server_identity entries anchor.public_key anchor.subject_der now reference with
  | None -> ()
  | Some (| _, _ |) -> ()

let ca_peer_finished_requires_authorized_path (suite:Trace.negotiated_suite) (scalar:Trace.traffic_secret)
    (client:Spec.bytes{S.length client <= 4100}) (wire:Spec.bytes)
    (anchor:trust_anchor) (reference:Identity.reference_identity)
    (now:Validity.utc_time) (lookup:revocation_lookup) (finished:Spec.bytes{S.length finished = 58})
  : Lemma
      (requires Trace.peer_finished_with_authorized_certificate suite scalar client wire
        (policy_for_ca anchor reference now lookup) == Some finished)
      (ensures exists (transcript entries:Frame.transcript) (point:Peer.public_point).
        Trace.peer_open_server_transcript suite scalar client wire == Some transcript /\
        Trace.peer_certificate_entries client wire transcript == Some entries /\
        policy_for_ca anchor reference now lookup entries point /\
        Credential.authorizes_leaf_key (policy_for_ca anchor reference now lookup) entries point /\
        Trace.peer_server_finished_matches scalar client wire transcript /\
        Trace.peer_checks_certificate_verify point client wire transcript) =
  Trace.peer_finished_requires_authorized_certificate suite scalar client wire
    (policy_for_ca anchor reference now lookup) finished

let honest_ca_peer_finishes
    (client:Spec.bytes{4 <= S.length client /\ S.length client <= 4100})
    (scalar:Trace.traffic_secret) (aes:bool) (chain:Spec.bytes{S.length chain <= 12000})
    (key:Trace.traffic_secret) (rnd:Spec.bytes{S.length rnd == 96}) (model:Trace.handshake_model)
    (anchor:trust_anchor) (reference:Identity.reference_identity)
    (now:Validity.utc_time) (lookup:revocation_lookup)
  : Lemma
      (requires Trace.modeled_handshake client aes chain key rnd == Some model /\
        Tls.Server.selected_peer_share (S.slice client 4 (S.length client)) == Some (Spec.x25519_public scalar) /\
        Credential.policy_accepts_startup_credential (policy_for_ca anchor reference now lookup) chain key)
      (ensures (match Trace.peer_finished_with_authorized_certificate model.suite scalar client
                       model.server_wire (policy_for_ca anchor reference now lookup) with
        | None -> False
        | Some finished -> Trace.modeled_client_finished model finished)) =
  Trace.honest_peer_finished_with_authorized_credential client scalar aes chain key rnd model
    (policy_for_ca anchor reference now lookup)
