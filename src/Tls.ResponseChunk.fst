module Tls.ResponseChunk

module S = FStar.Seq
module Stream = Tls.SocketIngress

type wire = Stream.wire

#set-options "--fuel 1 --ifuel 1 --split_queries always --z3rlimit 100"

private let minimum (a b:nat) : Tot nat = if a <= b then a else b

noextract let response_suffix (header body:wire) (sent:nat{sent <= S.length header + S.length body}) : GTot wire =
  if sent <= S.length header then
    S.append (S.slice header sent (S.length header)) body
  else S.slice body (sent - S.length header) (S.length body)

let response_suffix_exact (header body:wire) (sent:nat{sent <= S.length header + S.length body})
  : Lemma
      (ensures response_suffix header body sent ==
        S.slice (S.append header body) sent (S.length header + S.length body)) =
  if sent <= S.length header then begin
    let prefix = S.slice header 0 sent in
    let tail = S.slice header sent (S.length header) in
    let rest = S.append tail body in
    S.lemma_split header sent;
    S.append_assoc prefix tail body;
    S.append_slices prefix rest;
    S.lemma_eq_elim rest (S.slice (S.append header body) sent (S.length header + S.length body))
  end else begin
    let offset = sent - S.length header in
    let prefix = S.slice body 0 offset in
    let tail = S.slice body offset (S.length body) in
    let prior = S.append header prefix in
    S.lemma_split body offset;
    S.append_assoc header prefix tail;
    S.append_slices prior tail;
    S.lemma_eq_elim tail (S.slice (S.append header body) sent (S.length header + S.length body))
  end

noextract let copy_chunk (limit:nat) (head:wire{S.length head <= limit}) (body:wire) : GTot wire =
  let count = minimum (limit - S.length head) (S.length body) in
  S.append head (S.slice body 0 count)

let copy_chunk_exact (limit:nat) (head:wire{S.length head <= limit}) (body:wire)
  : Lemma
      (let count = minimum limit (S.length head + S.length body) in
       S.length (copy_chunk limit head body) == count /\
       copy_chunk limit head body == S.slice (S.append head body) 0 count) =
  let body_count = minimum (limit - S.length head) (S.length body) in
  let prefix = S.slice body 0 body_count in
  let tail = S.slice body body_count (S.length body) in
  let chunk = S.append head prefix in
  S.lemma_split body body_count;
  S.append_assoc head prefix tail;
  S.lemma_len_append head prefix;
  S.append_slices chunk tail;
  S.lemma_eq_elim chunk (S.slice (S.append head body) 0 (S.length chunk))

noextract let response_chunk (limit:nat) (header:wire{S.length header <= limit}) (body:wire)
    (sent:nat{sent <= S.length header + S.length body}) : GTot wire =
  if sent <= S.length header then copy_chunk limit (S.slice header sent (S.length header)) body
  else copy_chunk limit S.empty (S.slice body (sent - S.length header) (S.length body))

let response_chunk_exact (limit:nat) (header:wire{S.length header <= limit}) (body:wire)
    (sent:nat{sent <= S.length header + S.length body})
  : Lemma
      (let size = S.length header + S.length body in
       let count = minimum limit (size - sent) in
       let chunk = response_chunk limit header body sent in
       S.length chunk == count /\
       chunk == S.slice (S.append header body) sent (sent + count)) =
  let full = S.append header body in
  let size = S.length full in
  let count = minimum limit (size - sent) in
  response_suffix_exact header body sent;
  if sent <= S.length header then
    copy_chunk_exact limit (S.slice header sent (S.length header)) body
  else begin
    let tail = S.slice body (sent - S.length header) (S.length body) in
    S.append_empty_l tail;
    copy_chunk_exact limit S.empty tail
  end;
  S.slice_slice full sent size 0 count

noextract
type response_history (limit:pos) (header:wire{S.length header <= limit}) (body:wire) : nat -> wire -> Type0 =
  | ResponseStart : response_history limit header body 0 S.empty
  | StageChunk :
      #sent:nat{sent < S.length header + S.length body} -> #staged:wire ->
      prior:response_history limit header body sent staged ->
      response_history limit header body (sent + S.length (response_chunk limit header body sent))
        (S.append staged (response_chunk limit header body sent))

let rec staged_plaintext_is_exact (limit:pos) (header:wire{S.length header <= limit}) (body:wire)
    (#sent:nat) (#staged:wire) (history:response_history limit header body sent staged)
  : Lemma
      (ensures sent <= S.length header + S.length body /\
        staged == S.slice (S.append header body) 0 sent /\
        (sent == S.length header + S.length body ==> staged == S.append header body))
      (decreases history) =
  let full = S.append header body in
  match history with
  | ResponseStart -> S.slice_is_empty full 0
  | StageChunk #_ #_ #_ #offset #_ prior ->
      staged_plaintext_is_exact limit header body prior;
      response_chunk_exact limit header body offset;
      let stop = offset + S.length (response_chunk limit header body offset) in
      let current = S.slice full 0 stop in
      S.lemma_split current offset;
      S.slice_slice full 0 stop 0 offset;
      S.slice_slice full 0 stop offset stop;
      S.slice_length full
