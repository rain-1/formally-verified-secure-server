module Tls.X509Path

module S = FStar.Seq
module Frame = Tls.PeerFinished
module Leaf = Tls.X509Leaf
module Extension = Tls.X509Extensions
module Signature = Tls.X509Signature
module Peer = Tls.PeerCertificate
module Validity = Tls.X509Validity
module Identity = Tls.X509Identity
module Names = Tls.X509Names

#set-options "--fuel 1 --ifuel 1 --split_queries always --z3rlimit 400"

(* Preserve each intermediate's pathLenConstraint for path-length validation. *)
noextract type intermediate_signing_purpose : list Leaf.certificate_entry -> Type =
  | DirectIssuance : leaf:Leaf.certificate_entry -> intermediate_signing_purpose [leaf]
  | IntermediateIssuance :
      first:Leaf.certificate_entry -> issuer:Leaf.certificate_entry -> rest:list Leaf.certificate_entry ->
      signed:Signature.signed_certificate{Signature.reads_signed_certificate issuer.Leaf.certificate signed} ->
      constraints:Extension.basic_constraints{constraints.Extension.authority /\
        Extension.path_issuer_constraints signed.Signature.tbs_contents == Some constraints} ->
      intermediate_signing_purpose (issuer :: rest) ->
      intermediate_signing_purpose (first :: issuer :: rest)

private let rec check_intermediate_signing_purpose (path:list Leaf.certificate_entry)
  : GTot (option (intermediate_signing_purpose path)) (decreases path) =
  match path with
  | [] -> None
  | [leaf] -> Some (DirectIssuance leaf)
  | first :: issuer :: rest ->
      match Signature.read_signed_certificate issuer.Leaf.certificate with
      | None -> None
      | Some signed ->
          match Extension.path_issuer_constraints signed.Signature.tbs_contents with
          | None -> None
          | Some constraints ->
              match check_intermediate_signing_purpose (issuer :: rest) with
              | None -> None
              | Some checked -> Some (IntermediateIssuance first issuer rest signed constraints checked)

private let rec certificate_in_path (certificate:Frame.transcript) (path:list Leaf.certificate_entry)
  : GTot bool (decreases path) =
  match path with
  | [] -> false
  | entry :: rest -> S.eq certificate entry.Leaf.certificate || certificate_in_path certificate rest

noextract let rec distinct_certificates (path:list Leaf.certificate_entry)
  : GTot bool (decreases path) =
  match path with
  | [] -> true
  | entry :: rest ->
      not (certificate_in_path entry.Leaf.certificate rest) && distinct_certificates rest

noextract let leaf_allows_server_signature (path:list Leaf.certificate_entry) : GTot bool =
  match path with
  | [] -> false
  | leaf :: _ ->
      match Signature.read_signed_certificate leaf.Leaf.certificate with
      | None -> false
      | Some signed -> Extension.permits_tls_server_signature signed.Signature.tbs_contents

noextract type signing_path (entries:Frame.transcript) (anchor:Peer.public_point) (now:Validity.utc_time) =
  (path:list Leaf.certificate_entry{
    Leaf.read_certificate_list entries == Some path /\ Validity.path_current path now /\
    distinct_certificates path /\ leaf_allows_server_signature path} &
    (Signature.path_signatures anchor path & intermediate_signing_purpose path))

noextract let check_received_signing_purpose (entries:Frame.transcript)
    (anchor:Peer.public_point) (now:Validity.utc_time)
  : GTot (option (signing_path entries anchor now)) =
  match Validity.check_current_path_signatures entries anchor now with
  | None -> None
  | Some (| path, signatures |) ->
      if not (distinct_certificates path && leaf_allows_server_signature path) then None else
      match check_intermediate_signing_purpose path with
      | None -> None
      | Some purpose -> Some (| path, (signatures, purpose) |)

private let within_path_length (constraints:Extension.basic_constraints) (intermediates_below:nat)
  : GTot bool =
  match constraints.Extension.path_limit with
  | None -> true
  | Some limit -> intermediates_below <= limit

noextract type name_comparison =
  matches:(Frame.transcript -> Frame.transcript -> GTot bool){
    forall name. matches name name}

private let der_equal (left right:Frame.transcript) : GTot bool = S.eq left right

private let rec match_path_names (matches:name_comparison) (anchor_subject:Frame.transcript)
    (issuer_of_child:Frame.transcript) (non_self_issued_below:nat)
    (#path:list Leaf.certificate_entry) (purpose:intermediate_signing_purpose path)
  : GTot bool (decreases path) =
  match purpose with
  | DirectIssuance _ -> matches issuer_of_child anchor_subject
  | IntermediateIssuance _ _ _ signed constraints remaining ->
      if not (within_path_length constraints non_self_issued_below) then false else
      match Leaf.tbs_names signed.Signature.tbs_contents with
      | None -> false
      | Some issuer ->
          let below = if matches issuer.Leaf.issuer_der issuer.Leaf.subject_der then
            non_self_issued_below else non_self_issued_below + 1 in
          matches issuer_of_child issuer.Leaf.subject_der &&
          match_path_names matches anchor_subject issuer.Leaf.issuer_der below remaining

noextract let names_and_path_lengths_match_using (matches:name_comparison)
    (anchor_subject:Frame.transcript)
    (#path:list Leaf.certificate_entry) (purpose:intermediate_signing_purpose path)
  : GTot bool =
  match path with
  | [] -> false
  | leaf :: _ ->
      match Signature.read_signed_certificate leaf.Leaf.certificate with
      | None -> false
      | Some signed ->
          match Leaf.tbs_names signed.Signature.tbs_contents with
          | None -> false
          | Some names -> match_path_names matches anchor_subject names.Leaf.issuer_der 0 purpose

noextract let names_and_path_lengths_match (anchor_subject:Frame.transcript)
    (#path:list Leaf.certificate_entry) (purpose:intermediate_signing_purpose path)
  : GTot bool =
  names_and_path_lengths_match_using der_equal anchor_subject purpose

private let rec der_check_implies_general_check (matches:name_comparison)
    (anchor_subject issuer_of_child:Frame.transcript) (exact_below:nat)
    (general_below:nat{general_below <= exact_below})
    (#path:list Leaf.certificate_entry) (purpose:intermediate_signing_purpose path)
  : Lemma
      (requires match_path_names der_equal anchor_subject issuer_of_child exact_below purpose)
      (ensures match_path_names matches anchor_subject issuer_of_child general_below purpose)
      (decreases path) =
  match purpose with
  | DirectIssuance _ -> ()
  | IntermediateIssuance _ _ _ signed constraints remaining ->
      (match constraints.Extension.path_limit with | None -> () | Some _ -> ());
      match Leaf.tbs_names signed.Signature.tbs_contents with
      | None -> ()
      | Some issuer ->
          let issuer_name = issuer.Leaf.issuer_der in
          let subject_name = issuer.Leaf.subject_der in
          let exact = if der_equal issuer_name subject_name then exact_below else exact_below + 1 in
          let general = if matches issuer_name subject_name then general_below else general_below + 1 in
          der_check_implies_general_check matches anchor_subject issuer_name exact general remaining

let exact_name_check_is_conservative (matches:name_comparison) (anchor_subject:Frame.transcript)
    (#path:list Leaf.certificate_entry) (purpose:intermediate_signing_purpose path)
  : Lemma
      (requires names_and_path_lengths_match anchor_subject purpose)
      (ensures names_and_path_lengths_match_using matches anchor_subject purpose) =
  match path with
  | [] -> ()
  | leaf :: _ ->
      match Signature.read_signed_certificate leaf.Leaf.certificate with
      | None -> ()
      | Some signed ->
          match Leaf.tbs_names signed.Signature.tbs_contents with
          | None -> ()
          | Some names -> der_check_implies_general_check matches anchor_subject names.Leaf.issuer_der 0 0 purpose

noextract let check_received_path_with_exact_names (entries:Frame.transcript)
    (anchor:Peer.public_point) (anchor_subject:Frame.transcript) (now:Validity.utc_time)
  : GTot (option (evidence:signing_path entries anchor now{
      let (| _, (_, purpose) |) = evidence in names_and_path_lengths_match anchor_subject purpose})) =
  match check_received_signing_purpose entries anchor now with
  | None -> None
  | Some evidence ->
      let (| _, (_, purpose) |) = evidence in
      if names_and_path_lengths_match anchor_subject purpose then Some evidence else None

noextract let leaf_matches_identity (path:list Leaf.certificate_entry)
    (reference:Identity.reference_identity) : GTot bool =
  match path with
  | [] -> false
  | leaf :: _ ->
      match Signature.read_signed_certificate leaf.Leaf.certificate with
      | None -> false
      | Some signed -> Identity.server_name_matches signed.Signature.tbs_contents reference

noextract let rec check_path_extensions (leaf:bool) (path:list Leaf.certificate_entry)
  : GTot bool (decreases path) =
  match path with
  | [] -> true
  | entry :: rest ->
      match Signature.read_signed_certificate entry.Leaf.certificate with
      | None -> false
      | Some signed ->
          let tbs = signed.Signature.tbs_contents in
          match Extension.read_extensions tbs, Leaf.tbs_names tbs with
          | Some extensions, Some names ->
              Names.framed_distinguished_name names.Leaf.issuer_der &&
              Names.framed_distinguished_name names.Leaf.subject_der &&
              Extension.supported_path_extensions leaf extensions &&
              (not leaf || Identity.subject_alt_name_is_supported tbs (S.length names.Leaf.subject_der = 2)) &&
              check_path_extensions false rest
          | _, _ -> false

noextract let check_path_and_server_identity (entries:Frame.transcript)
    (anchor:Peer.public_point) (anchor_subject:Frame.transcript) (now:Validity.utc_time)
    (reference:Identity.reference_identity)
  : GTot (option (evidence:signing_path entries anchor now{
      let (| path, (_, purpose) |) = evidence in
      names_and_path_lengths_match anchor_subject purpose /\
      leaf_matches_identity path reference /\ check_path_extensions true path})) =
  match check_received_path_with_exact_names entries anchor anchor_subject now with
  | None -> None
  | Some evidence ->
      let (| path, _ |) = evidence in
      if leaf_matches_identity path reference && check_path_extensions true path
      then Some evidence else None
