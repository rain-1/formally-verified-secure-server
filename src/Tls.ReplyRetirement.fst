module Tls.ReplyRetirement

module S = FStar.Seq
module Chunks = Tls.ResponseChunk
module Egress = Tls.SocketEgress
module Ingress = Tls.SocketIngress

type wire = Chunks.wire

(* The seal relation is supplied by the public TLS record contract. A single
   transition ties the selected plaintext chunk to its queued ciphertext. *)
noextract
type reply_output (limit:pos) (capacity:nat) (header:wire{S.length header <= limit}) (body:wire)
    (seals:wire -> wire -> prop) : nat -> wire -> wire -> wire -> wire -> Type0 =
  | ReplyStart : reply_output limit capacity header body seals 0 S.empty S.empty S.empty S.empty
  | SealReplyChunk :
      #cursor:nat{cursor < S.length header + S.length body} ->
      #plaintext:wire -> #staged:wire -> #sent:wire ->
      prior:reply_output limit capacity header body seals cursor plaintext staged sent S.empty ->
      record:wire{0 < S.length record /\ S.length record <= capacity /\
        seals (Chunks.response_chunk limit header body cursor) record} ->
      reply_output limit capacity header body seals
        (cursor + S.length (Chunks.response_chunk limit header body cursor))
        (S.append plaintext (Chunks.response_chunk limit header body cursor))
        (S.append staged record) sent record
  | WriteReplyChunk :
      #cursor:nat -> #plaintext:wire -> #staged:wire -> #sent:wire -> #pending:wire ->
      prior:reply_output limit capacity header body seals cursor plaintext staged sent pending ->
      count:nat{0 < count /\ count <= S.length pending} ->
      reply_output limit capacity header body seals cursor plaintext staged
        (S.append sent (S.slice pending 0 count)) (S.slice pending count (S.length pending))
  | RetryReplyWrite :
      #cursor:nat -> #plaintext:wire -> #staged:wire -> #sent:wire -> #pending:wire ->
      prior:reply_output limit capacity header body seals cursor plaintext staged sent pending ->
      reply_output limit capacity header body seals cursor plaintext staged sent pending

private let rec plaintext_history (limit:pos) (capacity:nat) (header:wire{S.length header <= limit})
    (body:wire) (seals:wire -> wire -> prop) (#cursor:nat) (#plaintext #staged #sent #pending:wire)
    (history:reply_output limit capacity header body seals cursor plaintext staged sent pending)
  : GTot (Chunks.response_history limit header body cursor plaintext) (decreases history) =
  match history with
  | ReplyStart -> Chunks.ResponseStart
  | SealReplyChunk prior _ ->
      Chunks.StageChunk (plaintext_history limit capacity header body seals prior)
  | WriteReplyChunk prior _ -> plaintext_history limit capacity header body seals prior
  | RetryReplyWrite prior -> plaintext_history limit capacity header body seals prior

private let rec wire_history (limit:pos) (capacity:nat) (header:wire{S.length header <= limit})
    (body:wire) (seals:wire -> wire -> prop) (#cursor:nat) (#plaintext #staged #sent #pending:wire)
    (history:reply_output limit capacity header body seals cursor plaintext staged sent pending)
  : GTot (Egress.egress_history capacity Egress.Sending staged sent pending) (decreases history) =
  match history with
  | ReplyStart -> Egress.EgressStart
  | SealReplyChunk prior record -> Egress.Stage (wire_history limit capacity header body seals prior) record false
  | WriteReplyChunk prior count -> Egress.SocketWrite (wire_history limit capacity header body seals prior) count
  | RetryReplyWrite prior -> Egress.WriteRetry (wire_history limit capacity header body seals prior)

let retired_reply_was_sent (limit:pos) (capacity:nat) (header:wire{S.length header <= limit})
    (body:wire) (seals:wire -> wire -> prop) (#cursor:nat) (#plaintext #staged #sent #pending:wire)
    (history:reply_output limit capacity header body seals cursor plaintext staged sent pending)
  : Lemma
      (requires cursor == S.length header + S.length body /\ S.length pending == 0)
      (ensures plaintext == S.append header body /\ staged == sent) =
  Chunks.staged_plaintext_is_exact limit header body (plaintext_history limit capacity header body seals history);
  Egress.egress_conserves_staged_bytes capacity (wire_history limit capacity header body seals history);
  S.lemma_empty pending;
  S.append_empty_r sent

let keep_alive_retirement_preserves_pipeline
    (request_capacity:nat) (#accepted #retired #request:wire)
    (input:Ingress.ingress_history request_capacity true accepted retired request)
    (consumed:pos{consumed <= S.length request})
    (limit:pos) (wire_capacity:nat) (header:wire{S.length header <= limit}) (body:wire)
    (seals:wire -> wire -> prop) (#cursor:nat) (#plaintext #staged #sent #pending:wire)
    (output:reply_output limit wire_capacity header body seals cursor plaintext staged sent pending)
  : Lemma
      (requires cursor == S.length header + S.length body /\ S.length pending == 0)
      (ensures plaintext == S.append header body /\ staged == sent /\
        (let completed = S.append retired (S.slice request 0 consumed) in
         let suffix = S.slice request consumed (S.length request) in
         S.length completed <= S.length accepted /\
         completed == S.slice accepted 0 (S.length completed) /\
         suffix == S.slice accepted (S.length completed) (S.length accepted))) =
  retired_reply_was_sent limit wire_capacity header body seals output;
  Ingress.ingress_retains_exact_suffix request_capacity (Ingress.CoreInput input consumed true)
