module Tls.RecordPrefix

open FStar.HyperStack.ST
module B = LowStar.Buffer
module S = FStar.Seq
module L = FStar.List.Tot
module U32 = FStar.UInt32
module U8 = FStar.UInt8
module Spec = Tls.Spec
module Ingress = Tls.SocketIngress
module Egress = Tls.SocketEgress
module Events = Tls.ConnectionLifetime
module Driver = Tls.DriverProgress
module Handshake = Tls.HandshakeDriver
module HandshakeBytes = Tls.HandshakeBytes
module Reactor = Tls.Reactor
module Snapshot = Tls.ReactorSnapshot
open Tls.Util
open Tls.State
open Tls.Conn

#set-options "--fuel 1 --ifuel 1 --split_queries always --z3rlimit 200"

noextract let complete_first_record (wire:Spec.bytes) (first_len:nat) : prop =
  5 <= S.length wire /\
  (let body_length = read_be16 wire 3 in
   body_length <= 16640 /\ first_len == 5 + body_length /\ first_len <= S.length wire)

let completeness_of_record_prefix (wire:Spec.bytes) (first_len:nat)
    (available:nat{available <= S.length wire})
  : Lemma
      (requires complete_first_record wire first_len)
      (ensures incomplete_record (S.slice wire 0 available) <==> available < first_len) =
  if available >= 5 then begin
    S.lemma_index_slice wire 0 available 3;
    S.lemma_index_slice wire 0 available 4
  end

private let input_footprint (st:stb) (tr:trb) (out app:ibuf) (res:resb) =
  B.loc_union (B.loc_union (B.loc_buffer st) (B.loc_buffer tr))
    (B.loc_union (B.loc_union (B.loc_buffer app) (B.loc_buffer out)) (B.loc_buffer res))

(* TCP may provide any proper prefix of the first TLS record. Calling the
   public input operation on that prefix leaves the protocol state intact. *)
noextract
val input_before_record_complete :
     st:stb -> tr:trb
  -> chain:ibuf -> clen:U32.t{U32.v clen = B.length chain /\ U32.v clen <= 12000}
  -> pkey:ibuf{B.length pkey = 32} -> rnd:ibuf{B.length rnd = 96}
  -> inp:ibuf -> inlen:U32.t{U32.v inlen = B.length inp}
  -> out:ibuf{B.length out = 20480} -> app:ibuf -> appcap:U32.t{U32.v appcap = B.length app}
  -> res:resb -> full:ibuf -> first_len:nat{U32.v inlen < first_len /\ first_len <= B.length full}
  -> Stack unit
     (requires fun h ->
       input_buffers h st tr chain pkey rnd inp out app res /\
       B.live h full /\ complete_first_record (B.as_seq h full) first_len /\
       B.as_seq h inp == S.slice (B.as_seq h full) 0 (U32.v inlen))
     (ensures fun h0 _ h1 ->
       B.modifies (input_footprint st tr out app res) h0 h1 /\
       B.as_seq h1 st == B.as_seq h0 st /\ B.as_seq h1 tr == B.as_seq h0 tr /\
       B.as_seq h1 app == B.as_seq h0 app /\ B.as_seq h1 out == B.as_seq h0 out /\
       B.get h1 res 0 == 0ul /\ B.get h1 res 1 == 0ul /\
       B.get h1 res 2 == 0ul /\ B.get h1 res 3 == 0ul)
let input_before_record_complete st tr chain clen pkey rnd inp inlen out app appcap res full first_len =
  let h = get () in
  completeness_of_record_prefix (B.as_seq h full) first_len (U32.v inlen);
  input st tr chain clen pkey rnd inp inlen out app appcap res

noextract let prefix_input (first_len:nat) =
  (size:U32.t{U32.v size < first_len} & random:ibuf{B.length random == 96})

noextract let rec prefix_input_buffers (h:FStar.HyperStack.mem) (st:stb) (tr:trb)
    (chain key full out app:ibuf) (res:resb) (#first_len:nat) (calls:list (prefix_input first_len))
  : prop =
  match calls with
  | [] -> True
  | (| _, random |) :: remaining ->
      input_buffers h st tr chain key random full out app res /\
      prefix_input_buffers h st tr chain key full out app res remaining

private let rec preserve_prefix_input_buffers (before after:FStar.HyperStack.mem) (st:stb) (tr:trb)
    (chain key full out app:ibuf) (res:resb) (#first_len:nat) (calls:list (prefix_input first_len))
  : Lemma
      (requires B.modifies (input_footprint st tr out app res) before after /\
        prefix_input_buffers before st tr chain key full out app res calls)
      (ensures prefix_input_buffers after st tr chain key full out app res calls)
      (decreases calls) =
  match calls with
  | [] -> ()
  | (| _, random |) :: remaining ->
      assert (input_buffers after st tr chain key random full out app res);
      preserve_prefix_input_buffers before after st tr chain key full out app res remaining

(* Prefix calls can use separately acquired random bytes. Only the random
   bytes available at the first complete ClientHello affect its flight. *)
noextract
val input_proper_prefixes_with_randomness :
     st:stb -> tr:trb
  -> chain:ibuf -> clen:U32.t{U32.v clen == B.length chain /\ U32.v clen <= 12000}
  -> key:ibuf{B.length key == 32}
  -> full:ibuf -> first_len:nat{first_len <= B.length full}
  -> out:ibuf{B.length out == 20480} -> app:ibuf -> appcap:U32.t{U32.v appcap == B.length app}
  -> res:resb -> calls:list (prefix_input first_len)
  -> Stack unit
      (requires fun h ->
        B.live h full /\ complete_first_record (B.as_seq h full) first_len /\
        prefix_input_buffers h st tr chain key full out app res calls)
      (ensures fun before _ after ->
        B.modifies (input_footprint st tr out app res) before after /\
        B.as_seq after full == B.as_seq before full /\
        B.as_seq after st == B.as_seq before st /\ B.as_seq after tr == B.as_seq before tr /\
        B.as_seq after out == B.as_seq before out /\ B.as_seq after app == B.as_seq before app)
      (decreases calls)
let rec input_proper_prefixes_with_randomness st tr chain clen key full first_len out app appcap res calls =
  match calls with
  | [] -> ()
  | (| size, random |) :: remaining ->
      let before = get () in
      let prefix = B.sub full 0ul size in
      input_before_record_complete st tr chain clen key random prefix size out app appcap res full first_len;
      let after = get () in
      B.modifies_buffer_elim full (input_footprint st tr out app res) before after;
      preserve_prefix_input_buffers before after st tr chain key full out app res remaining;
      input_proper_prefixes_with_randomness st tr chain clen key full first_len out app appcap res remaining

private let rec repeated_randomness_buffers (h:FStar.HyperStack.mem) (st:stb) (tr:trb)
    (chain key full out app:ibuf) (res:resb) (#first_len:nat) (random:ibuf{B.length random == 96})
    (sizes:list (size:U32.t{U32.v size < first_len}))
  : Lemma
      (requires input_buffers h st tr chain key random full out app res)
      (ensures prefix_input_buffers h st tr chain key full out app res
        (L.map #_ #(prefix_input first_len) (fun size -> (| size, random |)) sizes))
      (decreases sizes) =
  match sizes with
  | [] -> ()
  | _ :: remaining -> repeated_randomness_buffers h st tr chain key full out app res random remaining

noextract
val input_proper_prefixes :
     st:stb -> tr:trb
  -> chain:ibuf -> clen:U32.t{U32.v clen = B.length chain /\ U32.v clen <= 12000}
  -> pkey:ibuf{B.length pkey = 32} -> rnd:ibuf{B.length rnd = 96}
  -> full:ibuf -> first_len:nat{first_len <= B.length full}
  -> out:ibuf{B.length out = 20480} -> app:ibuf -> appcap:U32.t{U32.v appcap = B.length app}
  -> res:resb -> sizes:list (n:U32.t{U32.v n < first_len})
  -> Stack unit
     (requires fun h -> input_buffers h st tr chain pkey rnd full out app res /\
       complete_first_record (B.as_seq h full) first_len)
     (ensures fun h0 _ h1 ->
       B.modifies (input_footprint st tr out app res) h0 h1 /\
       B.as_seq h1 full == B.as_seq h0 full /\
       B.as_seq h1 st == B.as_seq h0 st /\ B.as_seq h1 tr == B.as_seq h0 tr /\
       B.as_seq h1 app == B.as_seq h0 app /\ B.as_seq h1 out == B.as_seq h0 out)
let input_proper_prefixes st tr chain clen pkey rnd full first_len out app appcap res sizes =
  let before = get () in
  repeated_randomness_buffers before st tr chain pkey full out app res rnd sizes;
  let calls = L.map #_ #(prefix_input first_len) (fun size -> (| size, rnd |)) sizes in
  input_proper_prefixes_with_randomness st tr chain clen pkey full first_len out app appcap res calls

private let hello_readiness_with_suffix (aes:bool) (wire:Spec.bytes)
    (rlen:nat{5 + rlen <= S.length wire}) (chain:Spec.bytes{S.length chain <= 12000})
    (key:Spec.bytes{S.length key = 32}) (rnd:Spec.bytes{S.length rnd = 96})
  : Lemma
      (requires (let first = S.slice wire 0 (5 + rlen) in
        client_hello_record_ready aes first (S.index first 0) rlen chain key rnd))
      (ensures client_hello_record_ready aes wire (S.index wire 0) rlen chain key rnd) =
  let last = 5 + rlen in
  S.lemma_index_slice wire 0 last 0;
  S.lemma_index_slice wire 0 last 5;
  S.lemma_index_slice wire 0 last 6;
  S.lemma_index_slice wire 0 last 7;
  S.lemma_index_slice wire 0 last 8;
  S.slice_slice wire 0 last 5 last

noextract
val hello_after_prefixes :
     st:stb -> tr:trb
  -> chain:ibuf -> clen:U32.t{U32.v clen = B.length chain /\ U32.v clen <= 12000}
  -> pkey:ibuf{B.length pkey = 32} -> rnd:ibuf{B.length rnd = 96}
  -> full:ibuf -> full_len:U32.t{U32.v full_len = B.length full}
  -> first_len:nat{first_len <= B.length full}
  -> out:ibuf{B.length out = 20480} -> app:ibuf -> appcap:U32.t{U32.v appcap = B.length app}
  -> res:resb -> sizes:list (n:U32.t{U32.v n < first_len})
  -> Stack unit
     (requires fun h ->
       input_buffers h st tr chain pkey rnd full out app res /\ phase_at h st == 0uy /\
       (let wire = B.as_seq h full in
        complete_first_record wire first_len /\
        (let first = S.slice wire 0 first_len in
         client_hello_record_ready (B.get h st (U32.v o_aesok) = 1uy) first (S.index first 0)
           (read_be16 wire 3) (B.as_seq h chain) (B.as_seq h pkey) (B.as_seq h rnd))))
     (ensures fun h0 _ h1 ->
       B.modifies (input_footprint st tr out app res) h0 h1 /\
       B.as_seq h1 full == B.as_seq h0 full /\ U32.v (B.get h1 res 0) == first_len /\
       (let wire = B.as_seq h0 full in
        reported_server_flight h0 h1 st tr chain pkey rnd full out res (read_be16 wire 3)))
let hello_after_prefixes st tr chain clen pkey rnd full full_len first_len out app appcap res sizes =
  let before = get () in
  input_proper_prefixes st tr chain clen pkey rnd full first_len out app appcap res sizes;
  let ready = get () in
  let writes = input_footprint st tr out app res in
  B.modifies_buffer_elim chain writes before ready;
  B.modifies_buffer_elim pkey writes before ready;
  B.modifies_buffer_elim rnd writes before ready;
  hello_readiness_with_suffix (B.get ready st (U32.v o_aesok) = 1uy)
    (B.as_seq ready full) (read_be16 (B.as_seq ready full) 3)
    (B.as_seq ready chain) (B.as_seq ready pkey) (B.as_seq ready rnd);
  input st tr chain clen pkey rnd full full_len out app appcap res;
  let after = get () in
  B.modifies_buffer_elim full writes ready after

private let same_finished_readiness (before after:FStar.HyperStack.mem) (st:stb)
    (first wire:Spec.bytes) (len:nat{len <= 16640 /\ 5 + len <= S.length first /\ 5 + len <= S.length wire})
  : Lemma
      (requires B.as_seq before st == B.as_seq after st /\
        S.slice first 0 5 == S.slice wire 0 5 /\ S.slice first 5 (5 + len) == S.slice wire 5 (5 + len) /\
        client_finished_ready before st first len)
      (ensures client_finished_ready after st wire len) =
  reveal_opaque (`%authenticated_client_finished) (authenticated_client_finished before st first len);
  reveal_opaque (`%authenticated_client_finished) (authenticated_client_finished after st wire len)

private let finished_readiness_with_suffix (before after:FStar.HyperStack.mem) (st:stb)
    (wire:Spec.bytes) (len:nat{len <= 16640 /\ 5 + len <= S.length wire})
  : Lemma
      (requires B.as_seq before st == B.as_seq after st /\
        client_finished_ready before st (S.slice wire 0 (5 + len)) len)
      (ensures client_finished_ready after st wire len) =
  let first = S.slice wire 0 (5 + len) in
  S.slice_slice wire 0 (5 + len) 0 5;
  S.slice_slice wire 0 (5 + len) 5 (5 + len);
  same_finished_readiness before after st first wire len

noextract
val finish_after_prefixes :
     st:stb -> tr:trb
  -> chain:ibuf -> clen:U32.t{U32.v clen = B.length chain /\ U32.v clen <= 12000}
  -> pkey:ibuf{B.length pkey = 32} -> rnd:ibuf{B.length rnd = 96}
  -> full:ibuf -> full_len:U32.t{U32.v full_len = B.length full}
  -> first_len:nat{first_len <= B.length full}
  -> out:ibuf{B.length out = 20480} -> app:ibuf -> appcap:U32.t{U32.v appcap = B.length app}
  -> res:resb -> sizes:list (n:U32.t{U32.v n < first_len})
  -> Stack unit
     (requires fun h ->
       input_buffers h st tr chain pkey rnd full out app res /\ phase_at h st == 1uy /\
       (let wire = B.as_seq h full in
        complete_first_record wire first_len /\
        (let first = S.slice wire 0 first_len in
         S.index first 0 == 23uy /\ client_finished_ready h st first (read_be16 wire 3))))
     (ensures fun h0 _ h1 ->
       B.modifies (input_footprint st tr out app res) h0 h1 /\
       B.as_seq h1 full == B.as_seq h0 full /\
       client_finished_result (B.as_seq h0 st) (B.as_seq h1 st) (B.as_seq h1 res) first_len)
let finish_after_prefixes st tr chain clen pkey rnd full full_len first_len out app appcap res sizes =
  let before = get () in
  input_proper_prefixes st tr chain clen pkey rnd full first_len out app appcap res sizes;
  let ready = get () in
  S.lemma_index_slice (B.as_seq ready full) 0 first_len 0;
  finished_readiness_with_suffix before ready st (B.as_seq ready full) (read_be16 (B.as_seq ready full) 3);
  input st tr chain clen pkey rnd full full_len out app appcap res;
  let after = get () in
  B.modifies_buffer_elim full (input_footprint st tr out app res) ready after

noextract
val discard_ccs_after_prefixes :
     st:stb -> tr:trb
  -> chain:ibuf -> clen:U32.t{U32.v clen = B.length chain /\ U32.v clen <= 12000}
  -> pkey:ibuf{B.length pkey = 32} -> rnd:ibuf{B.length rnd = 96}
  -> full:ibuf -> full_len:U32.t{U32.v full_len = B.length full}
  -> out:ibuf{B.length out = 20480} -> app:ibuf -> appcap:U32.t{U32.v appcap = B.length app}
  -> res:resb -> sizes:list (n:U32.t{U32.v n < 6})
  -> Stack unit
     (requires fun h ->
       input_buffers h st tr chain pkey rnd full out app res /\ phase_at h st == 1uy /\
       compatibility_ccs_record (B.as_seq h full))
     (ensures fun h0 _ h1 ->
       B.modifies (input_footprint st tr out app res) h0 h1 /\
       B.as_seq h1 full == B.as_seq h0 full /\ B.as_seq h1 st == B.as_seq h0 st /\
       B.as_seq h1 tr == B.as_seq h0 tr /\ B.as_seq h1 app == B.as_seq h0 app /\
       B.as_seq h1 out == B.as_seq h0 out /\ compatibility_ccs_result h1 res)
let discard_ccs_after_prefixes st tr chain clen pkey rnd full full_len out app appcap res sizes =
  let before = get () in
  assert (complete_first_record (B.as_seq before full) 6);
  input_proper_prefixes st tr chain clen pkey rnd full 6 out app appcap res sizes;
  let ready = get () in
  input st tr chain clen pkey rnd full full_len out app appcap res;
  let after = get () in
  B.modifies_buffer_elim full (input_footprint st tr out app res) ready after

(* The driver offers the suffix after consuming the compatibility record.
   Viewing that suffix here gives the same input bytes as receive compaction. *)
noextract
val finish_after_coalesced_ccs :
     st:stb -> tr:trb
  -> chain:ibuf -> clen:U32.t{U32.v clen = B.length chain /\ U32.v clen <= 12000}
  -> pkey:ibuf{B.length pkey = 32} -> rnd:ibuf{B.length rnd = 96}
  -> full:ibuf -> full_len:U32.t{6 <= U32.v full_len /\ U32.v full_len = B.length full}
  -> finished_len:nat{6 + finished_len <= B.length full}
  -> out:ibuf{B.length out = 20480} -> app:ibuf -> appcap:U32.t{U32.v appcap = B.length app}
  -> res:resb -> sizes:list (n:U32.t{U32.v n < 6})
  -> Stack unit
     (requires fun h ->
       input_buffers h st tr chain pkey rnd full out app res /\ phase_at h st == 1uy /\
       (let wire = B.as_seq h full in
        compatibility_ccs_record wire /\
        (let pending = S.slice wire 6 (S.length wire) in
         complete_first_record pending finished_len /\
         (let first = S.slice pending 0 finished_len in
          S.index first 0 == 23uy /\ client_finished_ready h st first (read_be16 pending 3)))))
     (ensures fun h0 _ h1 ->
       B.modifies (input_footprint st tr out app res) h0 h1 /\
       B.as_seq h1 full == B.as_seq h0 full /\
       client_finished_result (B.as_seq h0 st) (B.as_seq h1 st) (B.as_seq h1 res) finished_len)
let finish_after_coalesced_ccs st tr chain clen pkey rnd full full_len finished_len out app appcap res sizes =
  let before = get () in
  discard_ccs_after_prefixes st tr chain clen pkey rnd full full_len out app appcap res sizes;
  let ready = get () in
  let pending_len = U32.sub full_len 6ul in
  let pending = B.sub full 6ul pending_len in
  let transfer_readiness () : Lemma
    (client_finished_ready ready st (S.slice (B.as_seq ready pending) 0 finished_len)
      (read_be16 (B.as_seq ready pending) 3)) =
    let wire = B.as_seq ready pending in
    let first = S.slice wire 0 finished_len in
    same_finished_readiness before ready st first first (read_be16 wire 3) in
  transfer_readiness ();
  finish_after_prefixes st tr chain clen pkey rnd pending pending_len finished_len out app appcap res [];
  let after = get () in
  B.modifies_buffer_elim full (input_footprint st tr out app res) ready after

let incomplete_record_has_read_space (pending:Spec.bytes) (capacity:nat{16645 <= capacity})
  : Lemma (incomplete_record pending ==> S.length pending < capacity) = ()

private let bytes_until_complete (first_len available:nat) : Tot nat =
  if available < first_len then first_len - available else 0

private let complete_record_stays_complete (wire:Spec.bytes) (first_len:nat)
    (available:nat{first_len <= available /\ available <= S.length wire})
  : Lemma
      (requires complete_first_record wire first_len)
      (ensures complete_first_record (S.slice wire 0 available) first_len) =
  S.lemma_index_slice wire 0 available 3;
  S.lemma_index_slice wire 0 available 4

private let append_adjacent_slices (wire:Spec.bytes) (start:nat) (middle:nat{start <= middle})
    (stop:nat{middle <= stop /\ stop <= S.length wire})
  : Lemma (S.append (S.slice wire start middle) (S.slice wire middle stop) == S.slice wire start stop) =
  let part = S.slice wire start stop in
  let split_at = middle - start in
  S.lemma_split part split_at;
  assert (S.append (S.slice part 0 split_at) (S.slice part split_at (S.length part)) == part);
  S.slice_slice wire start stop 0 split_at;
  S.slice_slice wire start stop split_at (stop - start)

noextract
type collected_record (capacity:nat) (wire:Spec.bytes) (first_len:nat)
    (initial:nat{initial <= S.length wire}) (consumed:Spec.bytes) = {
  available: n:nat{initial <= n /\ first_len <= n /\ n <= capacity /\ n <= S.length wire /\
    complete_first_record (S.slice wire 0 n) first_len};
  positive_reads: n:nat{n <= bytes_until_complete first_len initial};
  (* Pending sizes before positive reads and at retry checkpoints. *)
  proper_prefixes: list (n:U32.t{U32.v n < first_len});
  ingress: Ingress.ingress_history capacity true
    (S.append consumed (S.slice wire 0 available)) consumed (S.slice wire 0 available);
}

private let rec record_read_retries
    (#capacity:nat) (#received #consumed #pending:Spec.bytes)
    (history:Ingress.ingress_history capacity true received consumed pending)
    (wakes:list (Events.watch_resumption Events.WatchRead))
  : GTot (Ingress.ingress_history capacity true received consumed pending)
      (decreases wakes) =
  match wakes with
  | [] -> history
  | (| _, resumed |) :: rest ->
      Events.a_resumption_uses_the_registered_interest resumed;
      record_read_retries (Ingress.SocketRetry history) rest

(* The read operation supplies the matching wakes for its retries and
   its eventual positive result. The socket reads the next stream slice
   and the reported count can be any admissible positive count. *)
noextract let rec collect_record
    (capacity:nat{16645 <= capacity}) (wire:Spec.bytes)
    (first_len:nat{complete_first_record wire first_len})
    (available:nat{available <= capacity /\ available <= S.length wire})
    (read:(offset:nat{offset < first_len} -> room:nat{room == capacity - offset} ->
      GTot (retries:list (Events.watch_resumption Events.WatchRead) &
        ready:Events.watch_resumption Events.WatchRead &
        count:nat{0 < count /\ count <= room /\ offset + count <= S.length wire})))
    (#received #consumed:Spec.bytes)
    (prior:Ingress.ingress_history capacity true received consumed (S.slice wire 0 available))
  : GTot (collected_record capacity wire first_len available consumed)
      (decreases (bytes_until_complete first_len available)) =
  if available >= first_len then begin
    complete_record_stays_complete wire first_len available;
    Ingress.ingress_conserves_received_bytes capacity prior;
    Mkcollected_record #capacity #wire #first_len #available #consumed available 0 [] prior
  end else begin
    completeness_of_record_prefix wire first_len available;
    incomplete_record_has_read_space (S.slice wire 0 available) capacity;
    let (| retries, ready, count |) = read available (capacity - available) in
    let (| _, resumed |) = ready in
    Events.a_resumption_uses_the_registered_interest resumed;
    let next = available + count in
    let bytes = S.slice wire available next in
    append_adjacent_slices wire 0 available next;
    let retried = record_read_retries prior retries in
    let later = collect_record capacity wire first_len next read (Ingress.SocketRead retried bytes) in
    let size : (n:U32.t{U32.v n < first_len}) = U32.uint_to_t available in
    let repeated = L.map #_ #(n:U32.t{U32.v n < first_len}) (fun _ -> size) retries in
    let prefixes = L.append repeated (size :: later.proper_prefixes) in
    Mkcollected_record #capacity #wire #first_len #available #consumed later.available
      (later.positive_reads + 1) prefixes later.ingress
  end

(* Apply the consuming result of a successful TLS input to the same history. *)
noextract let consume_collected_record
    (#capacity:nat) (#wire:Spec.bytes) (#first_len:nat)
    (#initial:nat{initial <= S.length wire}) (#consumed:Spec.bytes)
    (record:collected_record capacity wire first_len initial consumed)
  : GTot (accepted:Spec.bytes{accepted == S.append consumed (S.slice wire 0 first_len)} &
      remaining:Spec.bytes{remaining == S.slice wire first_len record.available} &
      Ingress.ingress_history capacity true
        (S.append consumed (S.slice wire 0 record.available)) accepted remaining) =
  let available = record.available in
  let pending = S.slice wire 0 available in
  S.lemma_len_slice wire 0 available;
  S.slice_slice wire 0 available 0 first_len;
  S.slice_slice wire 0 available first_len available;
  let accepted = S.append consumed (S.slice pending 0 first_len) in
  let remaining = S.slice pending first_len (S.length pending) in
  (| accepted, remaining, Ingress.CoreInput record.ingress first_len true |)

type handshake_input =
  | ClientHello
  | CompatibilityCcs
  | ClientFinished

noextract let collected_handshake_ready
    (kind:handshake_input) (h:FStar.HyperStack.mem) (st:stb)
    (chain:ibuf{B.length chain <= 12000}) (key:ibuf{B.length key = 32})
    (rnd:ibuf{B.length rnd = 96}) (wire:Spec.bytes) (first_len:nat) : prop =
  complete_first_record wire first_len /\
  (let len = read_be16 wire 3 in
   let first = S.slice wire 0 first_len in
   match kind with
   | ClientHello ->
       phase_at h st == 0uy /\
       client_hello_record_ready (B.get h st (U32.v o_aesok) = 1uy) first (S.index first 0)
         len (B.as_seq h chain) (B.as_seq h key) (B.as_seq h rnd)
   | CompatibilityCcs ->
       phase_at h st == 1uy /\ first_len == 6 /\ compatibility_ccs_record wire
   | ClientFinished ->
       phase_at h st == 1uy /\ S.index first 0 == 23uy /\ client_finished_ready h st first len)

noextract let collected_handshake_result
    (kind:handshake_input) (before after:FStar.HyperStack.mem) (st:stb) (tr:trb)
    (chain:ibuf{B.length chain <= 12000}) (key:ibuf{B.length key = 32})
    (rnd:ibuf{B.length rnd = 96}) (full:ibuf) (first_len:nat)
    (out:ibuf{B.length out = 20480}) (app:ibuf) (res:resb) : prop =
  match kind with
  | ClientHello ->
      5 <= B.length full /\
      reported_server_flight before after st tr chain key rnd full out res
        (read_be16 (B.as_seq before full) 3)
  | CompatibilityCcs ->
      compatibility_ccs_result after res /\
      B.as_seq after st == B.as_seq before st /\ B.as_seq after tr == B.as_seq before tr /\
      B.as_seq after out == B.as_seq before out /\ B.as_seq after app == B.as_seq before app
  | ClientFinished ->
      client_finished_result (B.as_seq before st) (B.as_seq after st)
        (B.as_seq after res) first_len

noextract let reported_ingress_consumption
    (capacity:nat) (wire previously_consumed:Spec.bytes) (available:nat) (reported:nat) : prop =
  reported <= available /\ available <= S.length wire /\
  (exists (accepted remaining:Spec.bytes).
    accepted == S.append previously_consumed (S.slice wire 0 reported) /\
    remaining == S.slice wire reported available /\
    (exists (_:Ingress.ingress_history capacity true
      (S.append previously_consumed (S.slice wire 0 available)) accepted remaining). True))

private let account_reported_consumption
    (#capacity:nat) (#wire:Spec.bytes) (#first_len:nat)
    (#initial:nat{initial <= S.length wire}) (#consumed:Spec.bytes)
    (record:collected_record capacity wire first_len initial consumed)
    (reported:nat{reported == first_len})
  : Lemma (reported_ingress_consumption capacity wire consumed record.available reported) =
  let (| accepted, remaining, history |) = consume_collected_record record in
  FStar.Classical.exists_intro (fun _ -> True) history;
  FStar.Classical.exists_intro (fun suffix ->
    suffix == S.slice wire reported record.available /\
    (exists (_:Ingress.ingress_history capacity true
      (S.append consumed (S.slice wire 0 record.available)) accepted suffix). True)) remaining;
  FStar.Classical.exists_intro (fun prefix ->
    prefix == S.append consumed (S.slice wire 0 reported) /\
    (exists suffix.
      suffix == S.slice wire reported record.available /\
      (exists (_:Ingress.ingress_history capacity true
        (S.append consumed (S.slice wire 0 record.available)) prefix suffix). True))) accepted

(* Replay the proper-prefix checkpoints from the socket history, then
   apply the first complete handshake record to the public core. *)
noextract
val handshake_after_collection :
     st:stb -> tr:trb
  -> chain:ibuf -> clen:U32.t{U32.v clen = B.length chain /\ U32.v clen <= 12000}
  -> pkey:ibuf{B.length pkey = 32} -> rnd:ibuf{B.length rnd = 96}
  -> #capacity:nat -> #wire:Spec.bytes -> #first_len:nat
  -> #initial:nat{initial <= S.length wire} -> #consumed:Spec.bytes
  -> record:collected_record capacity wire first_len initial consumed
  -> full:ibuf{B.length full == record.available}
  -> full_len:U32.t{U32.v full_len == B.length full}
  -> out:ibuf{B.length out = 20480} -> app:ibuf -> appcap:U32.t{U32.v appcap = B.length app}
  -> res:resb -> kind:handshake_input
  -> Stack unit
     (requires fun h ->
       input_buffers h st tr chain pkey rnd full out app res /\
       B.as_seq h full == S.slice wire 0 record.available /\
       collected_handshake_ready kind h st chain pkey rnd (B.as_seq h full) first_len)
     (ensures fun h0 _ h1 ->
       B.modifies (input_footprint st tr out app res) h0 h1 /\
       B.as_seq h1 full == B.as_seq h0 full /\
       U32.v (B.get h1 res 0) == first_len /\
       collected_handshake_result kind h0 h1 st tr chain pkey rnd full first_len out app res /\
       reported_ingress_consumption capacity wire consumed record.available (U32.v (B.get h1 res 0)))
let handshake_after_collection st tr chain clen pkey rnd #capacity #wire #first_len #initial #consumed
    record full full_len out app appcap res kind =
  (match kind with
   | ClientHello ->
       hello_after_prefixes st tr chain clen pkey rnd full full_len first_len out app appcap res
         record.proper_prefixes
   | CompatibilityCcs ->
       discard_ccs_after_prefixes st tr chain clen pkey rnd full full_len out app appcap res
         record.proper_prefixes
   | ClientFinished ->
       finish_after_prefixes st tr chain clen pkey rnd full full_len first_len out app appcap res
         record.proper_prefixes);
  let after = get () in
  account_reported_consumption record (U32.v (B.get after res 0))

noextract let handshake_output_drained
    (before:Driver.drive_state) (staged:Egress.wire)
    (h:FStar.HyperStack.mem) (out:ibuf{B.length out == 20480}) (res:resb) : prop =
  let consumed = U32.v (B.get h res 0) in
  let written = U32.v (B.get h res 1) in
  0 < consumed /\ consumed <= before.wire_pending /\
  written <= B.length out /\ B.get h res 2 == 0ul /\ B.get h res 3 == 0ul /\
  (let emitted = S.slice (B.as_seq h out) 0 written in
   let stream = S.append staged emitted in
   (exists (after:Driver.drive_state) (writes:nat).
      after.wire_pending == before.wire_pending - consumed /\
      after.request_pending == before.request_pending /\
      after.response_remaining == before.response_remaining /\
      after.output_pending == 0 /\ Driver.next_action after true false == Driver.ReceiveTls /\
      writes <= written /\
      (exists (history:Egress.egress_history 20480 Egress.Sending stream stream S.empty).
        Egress.current_record_writes 20480 history == (written, writes))))

#push-options "--z3rlimit 400"
private let drain_reported_handshake_output
    (#capacity:nat) (#wire:Spec.bytes) (#first_len:nat)
    (#initial:nat{initial <= S.length wire}) (#consumed:Spec.bytes)
    (#staged #sent:Egress.wire)
    (record:collected_record capacity wire first_len initial consumed)
    (before:Driver.drive_state{before.wire_pending == record.available /\
      Driver.next_action before true false == Driver.ReceiveTls})
    (output:Egress.egress_history 20480 Egress.Sending staged sent S.empty)
    (write:Driver.writable_service) (h:FStar.HyperStack.mem)
    (out:ibuf{B.length out == 20480}) (res:resb)
  : Lemma
      (requires 0 < U32.v (B.get h res 0) /\ U32.v (B.get h res 0) <= record.available /\
        U32.v (B.get h res 1) <= B.length out /\ B.get h res 2 == 0ul /\ B.get h res 3 == 0ul)
      (ensures handshake_output_drained before staged h out res) =
  let consumed = U32.v (B.get h res 0) in
  let written = U32.v (B.get h res 1) in
  let pending = S.slice wire 0 record.available in
  let emitted = S.slice (B.as_seq h out) 0 written in
  S.lemma_len_slice wire 0 record.available;
  S.lemma_len_slice (B.as_seq h out) 0 written;
  let (| after, writes, _, drained |) =
    Driver.receive_and_drain_tls_output before #_ #_ #_ #_ #pending
      record.ingress output consumed false 0 emitted write in
  let stream = S.append staged emitted in
  let has_drained_stream (writes:nat) =
    exists (history:Egress.egress_history 20480 Egress.Sending stream stream S.empty).
      Egress.current_record_writes 20480 history == (written, writes) in
  let matches_driver (next:Driver.drive_state) (count:nat) : prop =
    next.wire_pending == before.wire_pending - consumed /\
    next.request_pending == before.request_pending /\
    next.response_remaining == before.response_remaining /\
    next.output_pending == 0 /\ Driver.next_action next true false == Driver.ReceiveTls /\
    count <= written /\ has_drained_stream count in
  FStar.Classical.exists_intro (fun history -> Egress.current_record_writes 20480 history == (written, writes))
    drained;
  FStar.Classical.exists_intro (matches_driver after) writes;
  FStar.Classical.exists_intro (fun next -> exists count. matches_driver next count) after
#pop-options

(* Use the result words of the public input call to drive both stream
   accounts. With no HTTP input pending, a writable wake cannot restart
   HTTP parsing. The write service models finite retries followed by progress. *)
noextract
val handshake_after_collection_and_drain :
     st:stb -> tr:trb
  -> chain:ibuf -> clen:U32.t{U32.v clen = B.length chain /\ U32.v clen <= 12000}
  -> pkey:ibuf{B.length pkey = 32} -> rnd:ibuf{B.length rnd = 96}
  -> #capacity:nat -> #wire:Spec.bytes -> #first_len:nat
  -> #initial:nat{initial <= S.length wire} -> #consumed:Spec.bytes
  -> record:collected_record capacity wire first_len initial consumed
  -> full:ibuf{B.length full == record.available}
  -> full_len:U32.t{U32.v full_len == B.length full}
  -> out:ibuf{B.length out = 20480} -> app:ibuf -> appcap:U32.t{U32.v appcap = B.length app}
  -> res:resb -> kind:handshake_input
  -> driver:Driver.drive_state{driver.wire_pending == record.available /\
       driver.request_pending == 0 /\ driver.response_remaining == 0 /\
       Driver.next_action driver true false == Driver.ReceiveTls}
  -> #staged:Egress.wire -> #sent:Egress.wire
  -> output:Egress.egress_history 20480 Egress.Sending staged sent S.empty
  -> write:Driver.writable_service
  -> Stack unit
     (requires fun h ->
       input_buffers h st tr chain pkey rnd full out app res /\
       B.as_seq h full == S.slice wire 0 record.available /\
       collected_handshake_ready kind h st chain pkey rnd (B.as_seq h full) first_len)
     (ensures fun h0 _ h1 ->
       B.modifies (input_footprint st tr out app res) h0 h1 /\
       B.as_seq h1 full == B.as_seq h0 full /\
       U32.v (B.get h1 res 0) == first_len /\
       collected_handshake_result kind h0 h1 st tr chain pkey rnd full first_len out app res /\
       reported_ingress_consumption capacity wire consumed record.available (U32.v (B.get h1 res 0)) /\
       handshake_output_drained driver staged h1 out res)

#push-options "--z3rlimit 400"
let handshake_after_collection_and_drain st tr chain clen pkey rnd
    #capacity #wire #first_len #initial #consumed record full full_len out app appcap res kind
    driver #staged #sent output write =
  let before = get () in
  handshake_after_collection st tr chain clen pkey rnd record full full_len out app appcap res kind;
  let after = get () in
  let check_report () : Lemma
    (U32.v (B.get after res 1) <= B.length out /\ B.get after res 2 == 0ul /\ B.get after res 3 == 0ul) =
    assert (collected_handshake_result kind before after st tr chain pkey rnd full first_len out app res);
    match kind with
    | ClientHello -> ()
    | CompatibilityCcs -> ()
    | ClientFinished -> () in
  check_report ();
  drain_reported_handshake_output record driver output write after out res
#pop-options

(* Phase zero may contain tentative ClientHello state after a failure. The
   suite byte has protocol meaning only after the first flight succeeds. *)
noextract let native_cipher_suite (h:FStar.HyperStack.mem) (st:stb) : GTot (option U8.t) =
  if phase_at h st = 1uy || phase_at h st = 2uy then Some (B.get h st (U32.v o_suite))
  else None

noextract let native_handshake_phase (c:Handshake.connection) (h:FStar.HyperStack.mem) (st:stb) : prop =
  phase_at h st == (if Handshake.WaitingForHello? c.handshake then 0uy else 1uy) /\
  native_cipher_suite h st == c.suite /\
  (phase_at h st == 0uy ==> (B.get h st (U32.v o_aesok) = 1uy) == c.aes_enabled)

noextract
val init_for_handshake_driver :
  st:stb -> aes_ok:FStar.UInt8.t -> now:nat ->
  Stack unit
    (requires fun h -> B.live h st)
    (ensures fun before _ after ->
      B.modifies (B.loc_buffer st) before after /\
      native_handshake_phase (Handshake.accept now (aes_ok = 1uy)) after st /\
      B.get after st (U32.v o_aesok) == (if aes_ok = 1uy then 1uy else 0uy))
let init_for_handshake_driver st aes_ok now =
  init st aes_ok

noextract let native_handshake_report (c:Handshake.connection)
    (h:FStar.HyperStack.mem) (st:stb) (res:resb)
    (fallback:Handshake.fallback_output (phase_at h st = 0uy))
    (report:Handshake.handshake_result) : prop =
  let count = U32.v (B.get h res 0) in
  let emitted = U32.v (B.get h res 1) in
  let status = B.get h res 3 in
  B.get h res 2 == 0ul /\
  (match report with
  | Handshake.InputFailed -> False
  | Handshake.NeedMore -> count == 0 /\ emitted == 0 /\ status == 0ul /\ native_handshake_phase c h st
  | Handshake.ServerFlight consumed outgoing suite ->
      Handshake.WaitingForHello? c.handshake /\
      status == 0ul /\ consumed == count /\ outgoing == emitted /\ phase_at h st == 1uy /\
      B.get h st (U32.v o_suite) == suite /\ (suite == 1uy ==> c.aes_enabled)
  | Handshake.CompatibilityCcs ->
      Handshake.WaitingForFinished? c.handshake /\
      status == 0ul /\ count == 6 /\ emitted == 0 /\ phase_at h st == 1uy
  | Handshake.ClientFinished consumed ->
      Handshake.WaitingForFinished? c.handshake /\
      status == 0ul /\ count == consumed /\ emitted == 0 /\ phase_at h st == 2uy
  | Handshake.TerminalInput consumed outgoing ->
      status <> 0ul /\ count == consumed /\
      (if status = 2ul && emitted = 0
       then (match fallback with | Some length -> outgoing == length | None -> False)
       else outgoing == emitted)
  | Handshake.ShutdownOutputFailed consumed ->
      status == 2ul /\ emitted == 0 /\ count == consumed /\ fallback == None)

(* The native input and close wrappers supply the result words and any
   synthesized shutdown output. A returning call follows a transition of
   the reachable pre-application driver, with no HTTP bytes introduced. *)
#push-options "--fuel 2 --z3rlimit 300"
noextract let handshake_cipher_preserved (before after:FStar.HyperStack.mem) (st:stb) (res:resb) : prop =
  (B.get after res 0 == 0ul ==> B.as_seq after st == B.as_seq before st) /\
  (phase_at before st == 1uy ==> B.get after st (U32.v o_suite) == B.get before st (U32.v o_suite))

noextract let apply_native_handshake_report
    (#now:nat) (#c:Handshake.connection{c.position == Handshake.Driving /\
      Driver.next_action c.drive true c.reply_active == Driver.ReceiveTls})
    (trace:Handshake.history now c) (at:nat{now <= at})
    (before after:FStar.HyperStack.mem) (st:stb)
    (wire:Spec.bytes{0 < S.length wire /\ S.length wire == c.drive.wire_pending})
    (res:resb{native_handshake_phase c before st /\
      result_bounds (B.as_seq after res) (S.length wire) 8192 /\
      handshake_input_result before after st wire res /\
      handshake_cipher_preserved before after st res /\
      (phase_at before st == 0uy /\ B.get after res 3 == 0ul /\ U32.v (B.get after res 0) > 0 ==>
        (let suite = B.get after st (U32.v o_suite) in
         (suite == 1uy \/ suite == 3uy) /\ (suite == 1uy ==> c.aes_enabled)))})
    (fallback:Handshake.fallback_output (phase_at after st = 0uy)) (register_ok:bool)
  : GTot (report:Handshake.handshake_result{native_handshake_report c after st res fallback report} &
      next:Handshake.connection{
        Handshake.next c at (Handshake.TlsResult report register_ok) == Some next /\
        next.suite == native_cipher_suite after st /\
        (match report with
         | Handshake.ShutdownOutputFailed consumed ->
             next.position == Handshake.Removed /\ next.drive.wire_pending + consumed == c.drive.wire_pending /\
             next.drive.output_pending == 0
         | _ -> True) /\
        (B.get after res 3 == 0ul ==>
          ((next.position == Handshake.Application) <==> phase_at after st == 2uy) /\
          (next.position <> Handshake.Application ==> native_handshake_phase next after st))} &
      Handshake.history at next) =
  Handshake.reachable_core_call_has_handshake_snapshot trace;
  let count = U32.v (B.get after res 0) in
  let emitted = U32.v (B.get after res 1) in
  let status = B.get after res 3 in
  let report =
    if count = 0 then Handshake.NeedMore
    else if status = 2ul && emitted = 0 then
      (match fallback with
       | Some length -> Handshake.TerminalInput count length
       | None -> Handshake.ShutdownOutputFailed count)
    else if status <> 0ul then Handshake.TerminalInput count emitted
    else if Handshake.WaitingForHello? c.handshake then
      Handshake.ServerFlight count emitted (B.get after st (U32.v o_suite))
    else if phase_at after st = 2uy then Handshake.ClientFinished count
    else Handshake.CompatibilityCcs in
  let event = Handshake.TlsResult report register_ok in
  match Handshake.next c at event with
  | Some next -> (| report, next, Handshake.Step trace at event next |)
  | None -> assert False; FStar.Pervasives.false_elim ()

private let handshake_output_memory (after closed:FStar.HyperStack.mem) (res:resb)
    (returned:bool) : GTot FStar.HyperStack.mem =
  if B.get after res 3 = 2ul && B.get after res 1 = 0ul && returned then closed else after

private let reported_flight_has_enabled_suite
    (before after:FStar.HyperStack.mem) (st:stb) (tr:trb)
    (chain:ibuf{B.length chain <= 12000}) (pkey:ibuf{B.length pkey == 32}) (rnd:ibuf{B.length rnd == 96})
    (wire:ibuf) (out:ibuf{B.length out == 20480}) (res:resb) (length:nat)
  : Lemma
      (requires reported_server_flight before after st tr chain pkey rnd wire out res length)
      (ensures (let suite = B.get after st (U32.v o_suite) in
        (suite == 1uy \/ suite == 3uy) /\ (suite == 1uy ==> B.get before st (U32.v o_aesok) == 1uy))) =
  let suite = B.get after st (U32.v o_suite) in
  let enabled = (suite == 1uy \/ suite == 3uy) /\ (suite == 1uy ==> B.get before st (U32.v o_aesok) == 1uy) in
  let aes = B.get before st (U32.v o_aesok) = 1uy in
  let client = S.slice (B.as_seq before wire) 5 (5 + length) in
  let data = S.slice (B.as_seq after out) 0 (U32.v (B.get after res 1)) in
  FStar.Classical.exists_elim enabled #bool
    #(fun alpn -> Tls.Server.established_handshake (B.as_seq after st) aes client (B.as_seq before rnd)
      (transcript after st tr) alpn (B.as_seq before chain) (B.as_seq before pkey) data)
    () (fun alpn ->
      Tls.Server.established_handshake_selects_suite (B.as_seq after st) aes alpn client (B.as_seq before rnd)
        (transcript after st tr) (B.as_seq before chain) (B.as_seq before pkey) data)

private let handshake_report_has_enabled_suite
    (before after:FStar.HyperStack.mem) (st:stb) (tr:trb)
    (chain:ibuf{B.length chain <= 12000}) (pkey:ibuf{B.length pkey == 32}) (rnd:ibuf{B.length rnd == 96})
    (wire:ibuf) (out:ibuf{B.length out == 20480}) (res:resb)
  : Lemma
      (requires phase_at before st == 0uy /\ B.get after res 3 == 0ul /\ U32.v (B.get after res 0) > 0 ==>
        9 <= B.length wire /\ reported_server_flight before after st tr chain pkey rnd wire out res
          (read_be16 (B.as_seq before wire) 3))
      (ensures phase_at before st == 0uy /\ B.get after res 3 == 0ul /\ U32.v (B.get after res 0) > 0 ==>
        (let suite = B.get after st (U32.v o_suite) in
         (suite == 1uy \/ suite == 3uy) /\ (suite == 1uy ==> B.get before st (U32.v o_aesok) == 1uy))) =
  if phase_at before st = 0uy && B.get after res 3 = 0ul && B.get after res 0 <> 0ul then
    reported_flight_has_enabled_suite before after st tr chain pkey rnd wire out res
      (read_be16 (B.as_seq before wire) 3)

(* The public input call sees the exact pending prefix of this history.
   Its report contributes the server flight or terminal alert bytes from
   the live output buffer, using the close buffer when shutdown synthesized an alert. *)
noextract let observe_native_handshake_input
    (#now:nat) (#c:Handshake.connection{c.position == Handshake.Driving /\
      Driver.next_action c.drive true c.reply_active == Driver.ReceiveTls})
    (#trace:Handshake.history now c) (prior:HandshakeBytes.observed_history now c trace)
    (live:Snapshot.iteration{Snapshot.agrees (Reactor.HandshakeHistory trace prior) live})
    (at:nat{now <= at}) (before after closed:FStar.HyperStack.mem) (st:stb{B.live before st /\ B.live after st})
    (tr:trb{B.live after tr}) (chain:ibuf{B.live before chain /\ B.length chain <= 12000})
    (pkey:ibuf{B.live before pkey /\ B.length pkey == 32}) (rnd:ibuf{B.live before rnd /\ B.length rnd == 96})
    (wire:ibuf{B.live before wire /\ 0 < B.length wire /\ B.length wire == c.drive.wire_pending /\
      B.as_seq before wire == (HandshakeBytes.collect_observed_bytes prior).wire.pending})
    (out:ibuf{B.live after out /\ B.length out == 20480})
    (res:resb{B.live after res /\ native_handshake_phase c before st /\
      result_bounds (B.as_seq after res) (B.length wire) 8192 /\
      handshake_input_result before after st (B.as_seq before wire) res /\
      handshake_cipher_preserved before after st res /\
      (phase_at before st == 0uy /\ B.get after res 3 == 0ul /\ U32.v (B.get after res 0) > 0 ==>
        9 <= B.length wire /\
        reported_server_flight before after st tr chain pkey rnd wire out res
          (read_be16 (B.as_seq before wire) 3))})
    (fallback:Handshake.fallback_output (phase_at after st = 0uy){
      (B.get after res 3 == 2ul /\ B.get after res 1 == 0ul ==>
        (match fallback with
         | Some length -> B.live closed out /\ alert_output after st 1uy 0uy (B.as_seq closed out) length closed
         | None -> True))})
    (register_ok:bool)
  : GTot (report:Handshake.handshake_result{native_handshake_report c after st res fallback report /\
        Snapshot.valid_handshake_report live (Some report)} &
      next:Handshake.connection{
        Handshake.next c at (Handshake.TlsResult report register_ok) == Some next /\
        next.suite == native_cipher_suite after st /\
        (match report with
         | Handshake.ShutdownOutputFailed consumed ->
             next.position == Handshake.Removed /\ next.drive.wire_pending + consumed == c.drive.wire_pending /\
             next.drive.output_pending == 0
         | _ -> True) /\
        (B.get after res 3 == 0ul ==>
          ((next.position == Handshake.Application) <==> phase_at after st == 2uy) /\
          (next.position <> Handshake.Application ==> native_handshake_phase next after st))} &
      emitted:Spec.bytes{
        S.length emitted == Snapshot.handshake_emitted (Some report) /\
        S.length emitted == HandshakeBytes.observed_length c next (Handshake.TlsResult report register_ok) /\
        emitted == S.slice (B.as_seq (handshake_output_memory after closed res (Some? fallback)) out) 0 (S.length emitted) /\
        (match report with
         | Handshake.ServerFlight count _ _ ->
             9 <= count /\ count <= 4105 /\ count <= B.length wire /\
             (exists (alpn:bool).
                Tls.Server.established_handshake (B.as_seq after st) (B.get before st (U32.v o_aesok) = 1uy)
                  (S.slice (B.as_seq before wire) 5 count) (B.as_seq before rnd)
                  (transcript after st tr) alpn (B.as_seq before chain) (B.as_seq before pkey) emitted)
         | _ -> True)} &
      observation:HandshakeBytes.observed_history at next
        (Handshake.Step trace at (Handshake.TlsResult report register_ok) next){
          observation == HandshakeBytes.ObserveStep prior at (Handshake.TlsResult report register_ok) next emitted} &
      step:Reactor.transition at (Reactor.Handshaking c) (Reactor.handshake_destination next){
        step == Reactor.HandshakeStep (Handshake.TlsResult report register_ok) next emitted /\
        (let reactor_prior = Reactor.HandshakeHistory trace prior in
         let seen = Reactor.advance reactor_prior at step in
         let updated = Snapshot.after_handshake_receive live (Some report) emitted register_ok in
         Snapshot.agrees seen updated /\ Reactor.written_wire seen == Reactor.written_wire reactor_prior /\
         updated.suite == native_cipher_suite after st /\
         (B.get after res 3 == 0ul ==> updated.native_phase == FStar.UInt8.v (phase_at after st)) /\
         (Reactor.driving (Reactor.handshake_destination next) ==>
           Snapshot.permits (Some (Snapshot.capture live)) (Snapshot.capture updated)))}) =
  let reactor_prior = Reactor.HandshakeHistory trace prior in
  Snapshot.capture_agrees reactor_prior live;
  handshake_report_has_enabled_suite before after st tr chain pkey rnd wire out res;
  let (| report, next, _ |) =
    apply_native_handshake_report trace at before after st (B.as_seq before wire) res fallback register_ok in
  let event = Handshake.TlsResult report register_ok in
  let h = handshake_output_memory after closed res (Some? fallback) in
  let n = Snapshot.handshake_emitted (Some report) in
  let data = S.slice (B.as_seq h out) 0 n in
  S.lemma_len_slice (B.as_seq h out) 0 n;
  (match report with
   | Handshake.ServerFlight count _ _ ->
       assert (phase_at before st == 0uy /\ B.get after res 3 == 0ul);
       let length = read_be16 (B.as_seq before wire) 3 in
       assert (reported_server_flight before after st tr chain pkey rnd wire out res length);
       assert (h == after /\ count == 5 + length /\ n == U32.v (B.get after res 1));
       assert (exists (alpn:bool).
         Tls.Server.established_handshake (B.as_seq after st) (B.get before st (U32.v o_aesok) = 1uy)
           (S.slice (B.as_seq before wire) 5 count) (B.as_seq before rnd)
           (transcript after st tr) alpn (B.as_seq before chain) (B.as_seq before pkey) data)
   | _ -> ());
  let (| observed_next, step |) =
    Snapshot.advance_live_handshake_receive reactor_prior at live (Some report) data register_ok in
  assert (observed_next == next);
  let updated = Snapshot.after_handshake_receive live (Some report) data register_ok in
  assert (updated.suite == (Reactor.socket (Reactor.handshake_destination next)).suite);
  assert (updated.suite == native_cipher_suite after st);
  assert (B.get after res 3 == 0ul ==> updated.native_phase == U8.v (phase_at after st));
  (| report, next, data, HandshakeBytes.ObserveStep prior at event next data, step |)
#pop-options
