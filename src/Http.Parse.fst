module Http.Parse
(* Verified Low-star HTTP/1.1 request parser (GET/HEAD subset).
   Proven: memory safety, and that an accepted request yields in-bounds
   offsets (target inside the header block, consumed <= input length).
   Complete requests consume through the first CRLFCRLF. Accepted requests
   satisfy the request-line grammar, field grammar, and body-framing policy. *)
open FStar.HyperStack.ST
module B = LowStar.Buffer
module MB = LowStar.Monotonic.Buffer
module IB = LowStar.ImmutableBuffer
module U32 = FStar.UInt32
module U8 = FStar.UInt8
module S = FStar.Seq
module HS = FStar.HyperStack
module Lit = LowStar.Literal

#set-options "--z3rlimit 200 --fuel 1 --ifuel 1"

type ibuf = B.buffer U8.t
type lbuf = IB.ibuffer U8.t
type idx (b:ibuf) = i:U32.t{U32.v i <= B.length b}

let lower (c:U8.t) : U8.t =
  if U8.gte c 65uy && U8.lte c 90uy then U8.add c 32uy else c

let is_tchar (c:U8.t) : bool =
  (U8.gte c 48uy && U8.lte c 57uy) || (U8.gte c 65uy && U8.lte c 90uy) ||
  (U8.gte c 97uy && U8.lte c 122uy) ||
  c = 33uy || c = 35uy || c = 36uy || c = 37uy || c = 38uy || c = 39uy ||
  c = 42uy || c = 43uy || c = 45uy || c = 46uy || c = 94uy || c = 95uy ||
  c = 96uy || c = 124uy || c = 126uy

let is_vis (c:U8.t) : bool = U8.gte c 33uy && U8.lte c 126uy
let is_val (c:U8.t) : bool = c = 32uy || c = 9uy || is_vis c

noextract let crlf_at (s:S.seq U8.t) (p:nat{p + 2 <= S.length s}) : prop =
  S.index s p == 13uy /\ S.index s (p + 1) == 10uy

inline_for_extraction let is_ows (c:U8.t) : bool = c = 32uy || c = 9uy

noextract let literal_matches (s:S.seq U8.t) (off:nat) (lit:S.seq U8.t)
  (j:nat) (ci:bool) : prop =
  off + S.length lit <= S.length s /\
  (forall (i:nat{j <= i /\ i < S.length lit}).
    (if ci then lower (S.index s (off + i)) else S.index s (off + i)) == S.index lit i)

noextract let field_name (s:S.seq U8.t) (lo:nat) (c:nat{lo <= c}) (name:Lit.ascii_string) : prop =
  let lit = Lit.u8s_of_ascii_string name in
  lo + S.length lit == c /\ literal_matches s lo lit 0 true

noextract let ows_between (s:S.seq U8.t) (lo:nat) (hi:nat) : prop =
  hi <= S.length s /\ (forall (i:nat{lo <= i /\ i < hi}). is_ows (S.index s i))

noextract let zero_content_length (s:S.seq U8.t) (lo:nat) (hi:nat{hi <= S.length s}) : prop =
  exists (i:nat{lo <= i /\ i < hi}).
    ows_between s lo i /\ S.index s i == 48uy /\ ows_between s (i + 1) hi

noextract let transfer_encoding : Lit.ascii_string =
  assert_norm (Lit.is_ascii_string "transfer-encoding");
  "transfer-encoding"

noextract let content_length : Lit.ascii_string =
  assert_norm (Lit.is_ascii_string "content-length");
  "content-length"

noextract let host_name : Lit.ascii_string =
  assert_norm (Lit.is_ascii_string "host");
  "host"

noextract let connection_name : Lit.ascii_string =
  assert_norm (Lit.is_ascii_string "connection");
  "connection"

noextract let close_word : Lit.ascii_string =
  assert_norm (Lit.is_ascii_string "close");
  "close"

noextract let contains_literal (s:S.seq U8.t) (lo hi:nat) (lit:S.seq U8.t) : prop =
  exists (i:nat{lo <= i /\ i + S.length lit <= hi}). literal_matches s i lit 0 true

(* The trimmed bounds are determined by the first and last non-whitespace bytes. *)
noextract let trimmed_value (s:S.seq U8.t) (lo first last:nat)
  (hi:nat{lo <= first /\ first <= last /\ last <= hi /\ hi <= S.length s}) : prop =
  ows_between s lo first /\ ows_between s last hi /\
  (first < hi ==> ~(is_ows (S.index s first))) /\
  (first < last ==> ~(is_ows (S.index s (last - 1))))

noextract let close_effect (s:S.seq U8.t) (lo:nat) (c:nat{lo <= c})
  (hi:nat{c < hi /\ hi <= S.length s}) (before after:U32.t) : prop =
  (field_name s lo c connection_name ==>
    (exists (first last:nat{c + 1 <= first /\ first <= last /\ last <= hi}).
      trimmed_value s (c + 1) first last hi /\
      (let matches = contains_literal s first last (Lit.u8s_of_ascii_string close_word) in
       (matches ==> after == 1ul) /\ (~matches ==> after == before)))) /\
  (~(field_name s lo c connection_name) ==> after == before)

noextract let field_at_colon (s:S.seq U8.t) (lo:nat) (c:nat{lo < c})
  (hi:nat{c < hi /\ hi <= S.length s}) (hosts:nat) (before after:U32.t) : prop =
  S.index s c == 58uy /\
  (forall (i:nat{lo <= i /\ i < c}). is_tchar (S.index s i)) /\
  (forall (i:nat{c < i /\ i < hi}). is_val (S.index s i)) /\
  ~(field_name s lo c transfer_encoding) /\
  (if hosts = 1 then field_name s lo c host_name else hosts == 0 /\ ~(field_name s lo c host_name)) /\
  (field_name s lo c content_length ==> zero_content_length s (c + 1) hi) /\
  close_effect s lo c hi before after

noextract let valid_field (s:S.seq U8.t) (lo:nat) (hi:nat{lo <= hi /\ hi <= S.length s}) (hosts:nat) (before after:U32.t) : prop =
  exists (c:nat{lo < c /\ c < hi}). field_at_colon s lo c hi hosts before after

(* The fields cover the whole interval, with an upper bound on line count
   and an exact count of case-insensitive Host field names. *)
noextract let rec header_fields (s:S.seq U8.t) (lo:nat) (hi:nat{lo <= hi /\ hi <= S.length s})
  (fuel:nat) (hosts:nat) (before after:U32.t) : Tot prop (decreases fuel) =
  (lo == hi /\ hosts == 0 /\ after == before) \/
  (fuel > 0 /\ (exists (e:nat{lo <= e /\ e + 2 <= hi}) (n:nat{n <= hosts}) (next:U32.t).
    valid_field s lo e n before next /\ crlf_at s e /\
    header_fields s (e + 2) hi (fuel - 1) (hosts - n) next after))

[@@"opaque_to_smt"]
noextract let header_section (s:S.seq U8.t) (e:nat) (consumed:nat{consumed <= S.length s}) (close:U32.t) : prop =
  e + 4 <= consumed /\ crlf_at s e /\ crlf_at s (consumed - 2) /\
  header_fields s (e + 2) (consumed - 2) 100 1 0ul close

noextract let get_method : Lit.ascii_string =
  assert_norm (Lit.is_ascii_string "GET ");
  "GET "

noextract let head_method : Lit.ascii_string =
  assert_norm (Lit.is_ascii_string "HEAD ");
  "HEAD "

noextract let http_version : Lit.ascii_string =
  assert_norm (Lit.is_ascii_string " HTTP/1.1");
  " HTTP/1.1"

noextract let request_line (s:S.seq U8.t) (meth:U32.t) (off len:nat) : prop =
  1 <= len /\ len <= 2048 /\ off + len + 11 <= S.length s /\
  ((meth == 0ul /\ off == 4 /\ literal_matches s 0 (Lit.u8s_of_ascii_string get_method) 0 false) \/
   (meth == 1ul /\ off == 5 /\ literal_matches s 0 (Lit.u8s_of_ascii_string head_method) 0 false)) /\
  (forall (i:nat{off <= i /\ i < off + len}). is_vis (S.index s i)) /\
  literal_matches s (off + len) (Lit.u8s_of_ascii_string http_version) 0 false /\
  crlf_at s (off + len + 9)

(* first position in [i,hi) holding byte c, or hi *)
val find_byte : b:ibuf -> hi:idx b -> i:idx b{U32.v i <= U32.v hi} -> c:U8.t
  -> Stack U32.t (requires fun h -> B.live h b)
     (ensures fun h0 r h1 -> h0 == h1 /\ U32.v i <= U32.v r /\ U32.v r <= U32.v hi /\
        (U32.v r < U32.v hi ==> S.index (B.as_seq h0 b) (U32.v r) == c) /\
        (forall (j:nat{U32.v i <= j /\ j < U32.v r}). S.index (B.as_seq h0 b) j <> c))
     (decreases (U32.v hi - U32.v i))
let rec find_byte b hi i c =
  if i = hi then hi else if B.index b i = c then i else find_byte b hi (U32.add i 1ul) c

(* first CRLF at position p with p+1 < hi, i.e. b[p]=13,b[p+1]=10; or hi *)
val find_crlf : b:ibuf -> hi:idx b -> i:idx b{U32.v i <= U32.v hi}
  -> Stack U32.t (requires fun h -> B.live h b)
     (ensures fun h0 r h1 -> h0 == h1 /\ U32.v i <= U32.v r /\ U32.v r <= U32.v hi /\
        (U32.v r < U32.v hi ==> U32.v r + 2 <= U32.v hi /\ crlf_at (B.as_seq h0 b) (U32.v r)) /\
        (forall (j:nat{U32.v i <= j /\ j < U32.v r /\ j + 2 <= U32.v hi}).
          ~(crlf_at (B.as_seq h0 b) j)))
     (decreases (U32.v hi - U32.v i))
let rec find_crlf b hi i =
  if U32.lt (U32.sub hi i) 2ul then hi
  else begin
    let c0 = B.index b i in
    let c1 = B.index b (U32.add i 1ul) in
    if c0 = 13uy && c1 = 10uy then i else find_crlf b hi (U32.add i 1ul)
  end

noextract let head_terminator (s:S.seq U8.t) (p:nat) : prop =
  p + 4 <= S.length s /\ crlf_at s p /\ crlf_at s (p + 2)

noextract let no_terminator_before (s:S.seq U8.t) (lo hi stop:nat) : prop =
  forall (p:nat{lo <= p /\ p < stop /\ p + 4 <= hi}). ~(head_terminator s p)

noextract let no_complete_head (s:S.seq U8.t) : prop =
  no_terminator_before s 0 (S.length s) (S.length s)

noextract let first_complete_head (s:S.seq U8.t) (consumed:nat) : prop =
  4 <= consumed /\ head_terminator s (consumed - 4) /\
  no_terminator_before s 0 (S.length s) (consumed - 4)

(* first position p of CRLFCRLF (p+4 <= hi), or hi *)
val find_end : b:ibuf -> hi:idx b{U32.v hi <= 65536} -> i:idx b{U32.v i <= U32.v hi}
  -> Stack U32.t (requires fun h -> B.live h b)
     (ensures fun h0 r h1 -> h0 == h1 /\ U32.v i <= U32.v r /\ U32.v r <= U32.v hi /\
        (U32.v r < U32.v hi ==> U32.v r + 4 <= U32.v hi /\
          head_terminator (B.as_seq h0 b) (U32.v r)) /\
        no_terminator_before (B.as_seq h0 b) (U32.v i) (U32.v hi) (U32.v r))
     (decreases (U32.v hi - U32.v i))
let rec find_end b hi i =
  if U32.lt (U32.sub hi i) 4ul then hi
  else begin
    let c0 = B.index b i in
    let c1 = B.index b (U32.add i 1ul) in
    let c2 = B.index b (U32.add i 2ul) in
    let c3 = B.index b (U32.add i 3ul) in
    if c0 = 13uy && c1 = 10uy && c2 = 13uy && c3 = 10uy then i else find_end b hi (U32.add i 1ul)
  end

val all_tchar : b:ibuf -> hi:idx b -> i:idx b{U32.v i <= U32.v hi}
  -> Stack bool (requires fun h -> B.live h b)
     (ensures fun h0 ok h1 -> h0 == h1 /\
       (ok <==> (forall (j:nat{U32.v i <= j /\ j < U32.v hi}). is_tchar (S.index (B.as_seq h0 b) j)))) (decreases (U32.v hi - U32.v i))
let rec all_tchar b hi i =
  if i = hi then true else if is_tchar (B.index b i) then all_tchar b hi (U32.add i 1ul) else false

val all_vis : b:ibuf -> hi:idx b -> i:idx b{U32.v i <= U32.v hi}
  -> Stack bool (requires fun h -> B.live h b)
     (ensures fun h0 ok h1 -> h0 == h1 /\
       (ok <==> (forall (j:nat{U32.v i <= j /\ j < U32.v hi}). is_vis (S.index (B.as_seq h0 b) j))))
     (decreases (U32.v hi - U32.v i))
let rec all_vis b hi i =
  if i = hi then true else if is_vis (B.index b i) then all_vis b hi (U32.add i 1ul) else false

val all_val : b:ibuf -> hi:idx b -> i:idx b{U32.v i <= U32.v hi}
  -> Stack bool (requires fun h -> B.live h b)
     (ensures fun h0 ok h1 -> h0 == h1 /\
       (ok <==> (forall (j:nat{U32.v i <= j /\ j < U32.v hi}). is_val (S.index (B.as_seq h0 b) j)))) (decreases (U32.v hi - U32.v i))
let rec all_val b hi i =
  if i = hi then true else if is_val (B.index b i) then all_val b hi (U32.add i 1ul) else false

(* skip SP/HTAB forward from i (bounded by hi) *)
val skip_ws : b:ibuf -> hi:idx b -> i:idx b{U32.v i <= U32.v hi}
  -> Stack U32.t (requires fun h -> B.live h b)
     (ensures fun h0 r h1 -> h0 == h1 /\ U32.v i <= U32.v r /\ U32.v r <= U32.v hi /\
       ows_between (B.as_seq h0 b) (U32.v i) (U32.v r) /\
       (U32.v r < U32.v hi ==> ~(is_ows (S.index (B.as_seq h0 b) (U32.v r)))))
     (decreases (U32.v hi - U32.v i))
let rec skip_ws b hi i =
  if i = hi then hi
  else (let c = B.index b i in if is_ows c then skip_ws b hi (U32.add i 1ul) else i)

(* Strip trailing SP/HTAB from [lo,hi). *)
val trim_end : b:ibuf -> lo:idx b -> hi:idx b{U32.v lo <= U32.v hi}
  -> Stack U32.t (requires fun h -> B.live h b)
     (ensures fun h0 r h1 -> h0 == h1 /\ U32.v lo <= U32.v r /\ U32.v r <= U32.v hi /\
       ows_between (B.as_seq h0 b) (U32.v r) (U32.v hi) /\
       (U32.v lo < U32.v r ==> ~(is_ows (S.index (B.as_seq h0 b) (U32.v r - 1)))))
     (decreases (U32.v hi - U32.v lo))
let rec trim_end b lo hi =
  if lo = hi then hi
  else (let c = B.index b (U32.sub hi 1ul) in
        if is_ows c then trim_end b lo (U32.sub hi 1ul) else hi)

(* literal matching; [ci]=true: ASCII case-insensitive (literal must be lowercase) *)
val match_loop : b:ibuf -> off:idx b -> lit:lbuf -> l:U32.t{U32.v l = B.length lit}
  -> ci:bool -> j:U32.t{U32.v j <= U32.v l /\ U32.v off + U32.v l <= B.length b}
  -> Stack bool (requires fun h -> B.live h b /\ B.live h lit)
     (ensures fun h0 ok h1 -> h0 == h1 /\
       (ok <==> literal_matches (B.as_seq h0 b) (U32.v off) (B.as_seq h0 lit) (U32.v j) ci)) (decreases (U32.v l - U32.v j))
let rec match_loop b off lit l ci j =
  if j = l then true
  else begin
    let c = B.index b (U32.add off j) in
    let d = MB.index lit j in
    let ok = if ci then lower c = d else c = d in
    if ok then match_loop b off lit l ci (U32.add j 1ul) else false
  end

val match_at : b:ibuf -> hi:idx b -> off:idx b -> lit:lbuf -> l:U32.t{U32.v l = B.length lit}
  -> ci:bool
  -> Stack bool (requires fun h -> B.live h b /\ B.live h lit)
     (ensures fun h0 r h1 -> h0 == h1 /\ (r <==> (U32.v off + U32.v l <= U32.v hi /\
         literal_matches (B.as_seq h0 b) (U32.v off) (B.as_seq h0 lit) 0 ci)))
let match_at b hi off lit l ci =
  if U32.lte off hi && U32.lte l (U32.sub hi off) then match_loop b off lit l ci 0ul else false

(* does [lo,hi) contain literal (ci) at some position? *)
val contains_ci : b:ibuf -> hi:idx b -> lit:lbuf -> l:U32.t{0 < U32.v l /\ U32.v l = B.length lit}
  -> i:idx b{U32.v i <= U32.v hi}
  -> Stack bool (requires fun h -> B.live h b /\ B.live h lit)
     (ensures fun h0 ok h1 -> h0 == h1 /\
       (ok <==> contains_literal (B.as_seq h0 b) (U32.v i) (U32.v hi) (B.as_seq h0 lit)))
     (decreases (U32.v hi - U32.v i))
let rec contains_ci b hi lit l i =
  if i = hi || U32.gt l (U32.sub hi i) then false
  else if match_at b hi i lit l true then true
  else contains_ci b hi lit l (U32.add i 1ul)

(* ---- result record (u32 array) ---- *)
(* res[0] status: 0 incomplete, 1 ok, 2 bad request, 3 method not allowed, 4 too large
   res[1] method (0 GET, 1 HEAD)   res[2] target offset   res[3] target length
   res[4] consumed bytes           res[5] close flag
   res[6] host header count        res[7] bad flag                              *)
type resbuf = r:B.buffer U32.t{B.length r = 8}

let ok_result (h:HS.mem) (res:resbuf) (n:U32.t) : prop =
  (U32.v (B.get h res 0) <> 0 ==> U32.v (B.get h res 4) <= U32.v n) /\
  (U32.v (B.get h res 0) = 1 ==>
    (U32.v (B.get h res 3) >= 1 /\
     U32.v (B.get h res 2) + U32.v (B.get h res 3) <= U32.v (B.get h res 4)))

val name_is : b:ibuf -> hi:idx b -> lo:idx b -> nlen:U32.t -> lit:lbuf -> l:U32.t{U32.v l = B.length lit}
  -> Stack bool (requires fun h -> B.live h b /\ B.live h lit)
     (ensures fun h0 ok h1 -> h0 == h1 /\
       (ok <==> (nlen == l /\ U32.v lo + U32.v l <= U32.v hi /\
         literal_matches (B.as_seq h0 b) (U32.v lo) (B.as_seq h0 lit) 0 true)))
let name_is b hi lo nlen lit l =
  if nlen = l then match_at b hi lo lit l true else false

noextract let grammatical_colon (s:S.seq U8.t) (lo:nat)
  (hi:nat{lo <= hi /\ hi <= S.length s}) (found:nat{lo <= found /\ found <= hi})
  (hosts:nat) (before after:U32.t)
  : Lemma (requires valid_field s lo hi hosts before after /\
      (found < hi ==> S.index s found == 58uy) /\
      (forall (p:nat{lo <= p /\ p < found}). S.index s p <> 58uy))
    (ensures lo < found /\ found < hi /\ field_at_colon s lo found hi hosts before after)
  = let prove (c:nat{lo < c /\ c < hi})
      : Lemma (requires field_at_colon s lo c hi hosts before after)
        (ensures c == found)
      = if found < c then begin
          assert (is_tchar (S.index s found));
          assert_norm (~(is_tchar 58uy))
        end else if c < found then assert (S.index s c <> 58uy) in
    FStar.Classical.forall_intro (FStar.Classical.move_requires prove)

noextract let trimmed_value_unique (s:S.seq U8.t) (lo:nat)
  (hi:nat{lo <= hi /\ hi <= S.length s})
  (a:nat{lo <= a /\ a <= hi}) (b:nat{a <= b /\ b <= hi})
  (c:nat{lo <= c /\ c <= hi}) (d:nat{c <= d /\ d <= hi})
  : Lemma (requires trimmed_value s lo a b hi /\ trimmed_value s lo c d hi)
    (ensures a == c /\ b == d)
  = if a < c then assert (is_ows (S.index s a))
    else if c < a then assert (is_ows (S.index s c))
    else if b < d then assert (is_ows (S.index s (d - 1)))
    else if d < b then assert (is_ows (S.index s (b - 1)))

noextract let zero_length_is_trimmed (s:S.seq U8.t) (lo:nat)
  (hi:nat{lo <= hi /\ hi <= S.length s})
  (vs:nat{lo <= vs /\ vs <= hi}) (ve:nat{vs <= ve /\ ve <= hi})
  : Lemma (requires zero_content_length s lo hi /\ trimmed_value s lo vs ve hi)
    (ensures ve == vs + 1 /\ S.index s vs == 48uy)
  = let prove (p:nat{lo <= p /\ p < hi})
      : Lemma (requires ows_between s lo p /\ S.index s p == 48uy /\ ows_between s (p + 1) hi)
        (ensures vs == p /\ ve == p + 1)
      = assert (trimmed_value s lo p (p + 1) hi);
        trimmed_value_unique s lo hi p (p + 1) vs ve in
    FStar.Classical.forall_intro (FStar.Classical.move_requires prove)

noextract let close_value_matches (s:S.seq U8.t) (lo:nat) (c:nat{lo < c})
  (hi:nat{c < hi /\ hi <= S.length s}) (before after:U32.t)
  (vs:nat{c + 1 <= vs /\ vs <= hi}) (ve:nat{vs <= ve /\ ve <= hi})
  : Lemma (requires field_name s lo c connection_name /\ close_effect s lo c hi before after /\
      trimmed_value s (c + 1) vs ve hi)
    (ensures (let found = contains_literal s vs ve (Lit.u8s_of_ascii_string close_word) in
      (found ==> after == 1ul) /\ (~found ==> after == before)))
  = let prove (a:nat{c + 1 <= a /\ a <= hi}) (b:nat{a <= b /\ b <= hi})
      : Lemma (requires trimmed_value s (c + 1) a b hi)
        (ensures vs == a /\ ve == b)
      = trimmed_value_unique s (c + 1) hi a b vs ve in
    let all (a:nat{c + 1 <= a /\ a <= hi}) : Lemma
      (forall (b:nat{a <= b /\ b <= hi}). trimmed_value s (c + 1) a b hi ==> vs == a /\ ve == b)
      = FStar.Classical.forall_intro (FStar.Classical.move_requires (prove a)) in
    FStar.Classical.forall_intro all

noextract let close_effect_unique (s:S.seq U8.t) (lo:nat) (c:nat{lo < c})
  (hi:nat{c < hi /\ hi <= S.length s}) (before a b:U32.t)
  : Lemma (requires close_effect s lo c hi before a /\ close_effect s lo c hi before b)
    (ensures a == b)
  = let matched () : Lemma (requires field_name s lo c connection_name) (ensures a == b) =
      let chosen (vs:nat{c + 1 <= vs /\ vs <= hi}) (ve:nat{vs <= ve /\ ve <= hi}) : prop =
        trimmed_value s (c + 1) vs ve hi /\
        (let found = contains_literal s vs ve (Lit.u8s_of_ascii_string close_word) in
         (found ==> a == 1ul) /\ (~found ==> a == before)) in
      let at (vs:nat{c + 1 <= vs /\ vs <= hi}) (ve:nat{vs <= ve /\ ve <= hi})
        : Lemma (requires chosen vs ve) (ensures a == b)
        = close_value_matches s lo c hi before b vs ve in
      let at_start (vs:nat{c + 1 <= vs /\ vs <= hi})
        : Lemma (forall (ve:nat{vs <= ve /\ ve <= hi}). chosen vs ve ==> a == b)
        = FStar.Classical.forall_intro (FStar.Classical.move_requires (at vs)) in
      FStar.Classical.forall_intro at_start in
    FStar.Classical.move_requires matched ()

noextract let valid_field_result_unique (s:S.seq U8.t) (lo:nat)
  (hi:nat{lo <= hi /\ hi <= S.length s}) (n m:nat) (before a b:U32.t)
  : Lemma (requires valid_field s lo hi n before a /\ valid_field s lo hi m before b)
    (ensures n == m /\ a == b)
  = assert_norm (~(is_tchar 58uy));
    FStar.Classical.exists_elim (n == m /\ a == b) #(c:nat{lo < c /\ c < hi})
      #(fun c -> field_at_colon s lo c hi n before a) () (fun c ->
        grammatical_colon s lo hi c m before b;
        close_effect_unique s lo c hi before a b)

noextract let allowed_field (s:S.seq U8.t) (lo:nat)
  (hi:nat{lo <= hi /\ hi <= S.length s}) (before:U32.t) : prop =
  exists (hosts:nat) (close:U32.t). valid_field s lo hi hosts before close

noextract let allowed_field_at_first_colon
  (s:S.seq U8.t) (lo:nat) (hi:nat{lo <= hi /\ hi <= S.length s})
  (c:nat{lo <= c /\ c <= hi}) (before:U32.t)
  : Lemma (requires (c < hi ==> S.index s c == 58uy) /\
      (forall (p:nat{lo <= p /\ p < c}). S.index s p <> 58uy))
    (ensures allowed_field s lo hi before ==>
      lo < c /\ c < hi /\
      (forall (p:nat{lo <= p /\ p < c}). is_tchar (S.index s p)) /\
      (forall (p:nat{c < p /\ p < hi}). is_val (S.index s p)) /\
      ~(field_name s lo c transfer_encoding) /\
      (field_name s lo c content_length ==> zero_content_length s (c + 1) hi))
  = let goal = lo < c /\ c < hi /\
      (forall (p:nat{lo <= p /\ p < c}). is_tchar (S.index s p)) /\
      (forall (p:nat{c < p /\ p < hi}). is_val (S.index s p)) /\
      ~(field_name s lo c transfer_encoding) /\
      (field_name s lo c content_length ==> zero_content_length s (c + 1) hi) in
    let prove () : Lemma (requires allowed_field s lo hi before) (ensures goal) =
      FStar.Classical.exists_elim goal #nat
        #(fun hosts -> exists (close:U32.t). valid_field s lo hi hosts before close) () (fun hosts ->
          FStar.Classical.exists_elim goal #U32.t
            #(valid_field s lo hi hosts before) () (fun close ->
              grammatical_colon s lo hi c hosts before close)) in
    FStar.Classical.move_requires prove ()

(* validate one header line [lo,hi); records effects in res *)
#push-options "--split_queries always"
val do_header : b:ibuf -> lo:idx b -> hi:idx b{U32.v lo <= U32.v hi} -> res:resbuf
  -> Stack unit
     (requires fun h -> B.live h b /\ B.live h res /\ B.disjoint b res /\ U32.v (B.get h res 6) < 100)
     (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer res) h0 h1 /\
       U32.v (B.get h0 res 6) <= U32.v (B.get h1 res 6) /\
       U32.v (B.get h1 res 6) <= U32.v (B.get h0 res 6) + 1 /\
       (B.get h1 res 7 == 0ul ==> B.get h0 res 7 == 0ul /\
         valid_field (B.as_seq h0 b) (U32.v lo) (U32.v hi)
           (U32.v (B.get h1 res 6) - U32.v (B.get h0 res 6))
           (B.get h0 res 5) (B.get h1 res 5)) /\
       (allowed_field (B.as_seq h0 b) (U32.v lo) (U32.v hi) (B.get h0 res 5) ==>
         B.get h1 res 7 == B.get h0 res 7))
let do_header b lo hi res =
  let start = get () in
  let c = find_byte b hi lo 58uy in   (* ':' *)
  let s () : GTot (S.seq U8.t) = B.as_seq start b in
  let before () : GTot U32.t = B.get start res 5 in
  let allowed () : prop = allowed_field (s ()) (U32.v lo) (U32.v hi) (before ()) in
  allowed_field_at_first_colon (s ()) (U32.v lo) (U32.v hi) (U32.v c) (before ());
  if c = hi || c = lo then (assert (~(allowed ())); B.upd res 7ul 1ul)
  else if not (all_tchar b c lo) then (assert (~(allowed ())); B.upd res 7ul 1ul)
  else if not (all_val b hi (U32.add c 1ul)) then (assert (~(allowed ())); B.upd res 7ul 1ul)
  else begin
    let nlen = U32.sub c lo in
    let vs = skip_ws b hi (U32.add c 1ul) in
    let ve = trim_end b vs hi in
    let l1, n1 = Lit.buf_len_of_literal "content-length" in
    assert_norm (List.Tot.length (String.list_of_string transfer_encoding) == 17);
    assert_norm (List.Tot.length (String.list_of_string host_name) == 4);
    assert_norm (List.Tot.length (String.list_of_string connection_name) == 10);
    if name_is b hi lo nlen l1 n1 then begin
      let grammar_has_zero ()
        : Lemma (requires zero_content_length (s ()) (U32.v c + 1) (U32.v hi))
          (ensures U32.v ve == U32.v vs + 1 /\ S.index (s ()) (U32.v vs) == 48uy)
        = zero_length_is_trimmed (s ()) (U32.v c + 1) (U32.v hi) (U32.v vs) (U32.v ve) in
      FStar.Classical.move_requires grammar_has_zero ();
      (* only "0" accepted: no request bodies *)
      if U32.sub ve vs = 1ul then begin
        let d = B.index b vs in
        if d = 48uy then begin
          let h = get () in
          assert (zero_content_length (B.as_seq h b) (U32.v c + 1) (U32.v hi));
          assert (~(field_name (B.as_seq h b) (U32.v lo) (U32.v c) transfer_encoding));
          assert (field_at_colon (B.as_seq h b) (U32.v lo) (U32.v c) (U32.v hi) 0 (B.get start res 5) (B.get start res 5));
          assert (valid_field (B.as_seq h b) (U32.v lo) (U32.v hi) 0 (B.get start res 5) (B.get start res 5))
        end else (assert (~(allowed ())); B.upd res 7ul 1ul)
      end else (assert (~(allowed ())); B.upd res 7ul 1ul)
    end else begin
      let l2, n2 = LowStar.Literal.buf_len_of_literal "transfer-encoding" in
      if name_is b hi lo nlen l2 n2 then (assert (~(allowed ())); B.upd res 7ul 1ul)
      else begin
        let h = get () in
        assert (~(field_name (B.as_seq h b) (U32.v lo) (U32.v c) transfer_encoding));
        assert (~(field_name (B.as_seq h b) (U32.v lo) (U32.v c) content_length));
        let l3, n3 = Lit.buf_len_of_literal "host" in
        let is_host = name_is b hi lo nlen l3 n3 in
        let host_count = FStar.Ghost.hide (if is_host then 1 else 0) in
        if is_host then begin
          let k = B.index res 6ul in
          if U32.lt k 100ul then B.upd res 6ul (U32.add k 1ul) else ()
        end else begin
          let l4, n4 = Lit.buf_len_of_literal "connection" in
          if name_is b hi lo nlen l4 n4 then begin
            let l5, n5 = Lit.buf_len_of_literal "close" in
            if contains_ci b ve l5 n5 vs then B.upd res 5ul 1ul else ();
            let done_ = get () in
            assert (trimmed_value (B.as_seq h b) (U32.v c + 1) (U32.v vs) (U32.v ve) (U32.v hi));
            assert (close_effect (B.as_seq h b) (U32.v lo) (U32.v c) (U32.v hi)
              (B.get start res 5) (B.get done_ res 5))
          end else ()
        end;
        let done_ = get () in
        assert (field_at_colon (B.as_seq h b) (U32.v lo) (U32.v c) (U32.v hi)
          (FStar.Ghost.reveal host_count) (B.get start res 5) (B.get done_ res 5));
        assert (valid_field (B.as_seq h b) (U32.v lo) (U32.v hi)
          (FStar.Ghost.reveal host_count) (B.get start res 5) (B.get done_ res 5))
      end
    end
  end
#pop-options

noextract let field_excludes_cr (s:S.seq U8.t) (lo:nat)
  (hi:nat{lo <= hi /\ hi <= S.length s}) (hosts:nat) (before after:U32.t)
  : Lemma (requires valid_field s lo hi hosts before after)
    (ensures forall (p:nat{lo <= p /\ p < hi}). S.index s p <> 13uy)
  = let at_colon (c:nat{lo < c /\ c < hi})
      : Lemma (requires field_at_colon s lo c hi hosts before after)
        (ensures forall (p:nat{lo <= p /\ p < hi}). S.index s p <> 13uy)
      = assert_norm (~(is_tchar 13uy) /\ ~(is_val 13uy)) in
    FStar.Classical.forall_intro (FStar.Classical.move_requires at_colon)

noextract let header_fields_tail (s:S.seq U8.t) (lo e:nat)
  (hi:nat{lo <= e /\ e + 2 <= hi /\ hi <= S.length s})
  (fuel hosts:nat) (before after:U32.t) : prop =
  exists (n:nat{n <= hosts}) (next:U32.t).
    valid_field s lo e n before next /\
    header_fields s (e + 2) hi fuel (hosts - n) next after

noextract let header_fields_first_line (s:S.seq U8.t) (lo:nat)
  (hi:nat{lo < hi /\ hi <= S.length s}) (found:nat{lo <= found /\ found <= hi})
  (fuel:pos) (hosts:nat) (before after:U32.t)
  : Lemma (requires header_fields s lo hi fuel hosts before after /\
      (found < hi ==> found + 2 <= hi /\ crlf_at s found) /\
      (forall (p:nat{lo <= p /\ p < found /\ p + 2 <= hi}). ~(crlf_at s p)))
    (ensures found + 2 <= hi /\ header_fields_tail s lo found hi (fuel - 1) hosts before after)
  = let witness (e:nat{lo <= e /\ e + 2 <= hi})
      (n:nat{n <= hosts}) (next:U32.t) : prop =
      valid_field s lo e n before next /\ crlf_at s e /\
      header_fields s (e + 2) hi (fuel - 1) (hosts - n) next after in
    let at_end (e:nat{lo <= e /\ e + 2 <= hi}) : Lemma
      (forall (n:nat{n <= hosts}) (next:U32.t). witness e n next ==> found == e)
      = let at_hosts (n:nat{n <= hosts}) : Lemma
          (forall (next:U32.t). witness e n next ==> found == e)
          = let at_close (next:U32.t) : Lemma (requires witness e n next) (ensures found == e)
              = if found < e then field_excludes_cr s lo e n before next
                else if e < found then assert (~(crlf_at s e)) in
            FStar.Classical.forall_intro (FStar.Classical.move_requires at_close) in
        FStar.Classical.forall_intro at_hosts in
    FStar.Classical.forall_intro at_end

noextract let header_fields_tail_matches (s:S.seq U8.t) (lo e:nat)
  (hi:nat{lo <= e /\ e + 2 <= hi /\ hi <= S.length s})
  (fuel hosts added:nat) (before current after:U32.t)
  : Lemma (requires header_fields_tail s lo e hi fuel hosts before after /\
      valid_field s lo e added before current)
    (ensures added <= hosts /\ header_fields s (e + 2) hi fuel (hosts - added) current after)
  = let at_hosts (n:nat{n <= hosts}) : Lemma
      (forall (next:U32.t). valid_field s lo e n before next ==> n == added /\ next == current)
      = let at_close (next:U32.t) : Lemma (requires valid_field s lo e n before next)
          (ensures n == added /\ next == current)
          = valid_field_result_unique s lo e n added before next current in
        FStar.Classical.forall_intro (FStar.Classical.move_requires at_close) in
    FStar.Classical.forall_intro at_hosts

(* Iterate over [pos, hend+2), where hend points to the final CRLFCRLF.
   Each step uses one unit of fuel and adds at most one Host to the count. *)
#push-options "--split_queries always"
val scan_headers : b:ibuf -> hend:idx b{U32.v hend + 4 <= B.length b}
  -> pos:idx b{U32.v pos <= U32.v hend + 2} -> res:resbuf -> fuel:U32.t
  -> Stack unit
     (requires fun h -> B.live h b /\ B.live h res /\ B.disjoint b res /\
        U32.v (B.get h res 6) + U32.v fuel <= 100)
     (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer res) h0 h1 /\
        U32.v (B.get h0 res 6) <= U32.v (B.get h1 res 6) /\
        (fuel = 0ul /\ U32.v pos < U32.v hend + 2 ==> B.get h1 res 7 == 1ul) /\
        (B.get h1 res 7 == 0ul ==> B.get h0 res 7 == 0ul /\
          header_fields (B.as_seq h0 b) (U32.v pos) (U32.v hend + 2) (U32.v fuel)
            (U32.v (B.get h1 res 6) - U32.v (B.get h0 res 6))
           (B.get h0 res 5) (B.get h1 res 5)) /\
        (forall (hosts:nat) (close:U32.t).
          B.get h0 res 7 == 0ul /\
          header_fields (B.as_seq h0 b) (U32.v pos) (U32.v hend + 2) (U32.v fuel)
            hosts (B.get h0 res 5) close ==>
          B.get h1 res 7 == 0ul /\
          U32.v (B.get h1 res 6) == U32.v (B.get h0 res 6) + hosts /\
          B.get h1 res 5 == close))
     (decreases (U32.v fuel))
let rec scan_headers b hend pos res fuel =
  let lim = U32.add hend 2ul in
  if pos = lim then ()
  else if fuel = 0ul then B.upd res 7ul 1ul
  else begin
    let h0 = get () in
    let le = find_crlf b lim pos in
    let s () : GTot (S.seq U8.t) = B.as_seq h0 b in
    let prev () : GTot U32.t = B.get h0 res 5 in
    let from_grammar (hosts:nat) : Lemma
      (forall (close:U32.t).
        header_fields (s ()) (U32.v pos) (U32.v lim) (U32.v fuel) hosts (prev ()) close ==>
        U32.v le + 2 <= U32.v lim /\
        header_fields_tail (s ()) (U32.v pos) (U32.v le) (U32.v lim) (U32.v fuel - 1) hosts (prev ()) close)
      = let at_close (close:U32.t) : Lemma
          (requires header_fields (s ()) (U32.v pos) (U32.v lim) (U32.v fuel) hosts (prev ()) close)
          (ensures U32.v le + 2 <= U32.v lim /\
            header_fields_tail (s ()) (U32.v pos) (U32.v le) (U32.v lim) (U32.v fuel - 1) hosts (prev ()) close)
          = header_fields_first_line (s ()) (U32.v pos) (U32.v lim) (U32.v le) (U32.v fuel)
              hosts (prev ()) close in
        FStar.Classical.forall_intro (FStar.Classical.move_requires at_close) in
    FStar.Classical.forall_intro from_grammar;
    if le = lim then B.upd res 7ul 1ul   (* no terminator: cannot happen, be safe *)
    else begin
      assert (U32.v pos <= U32.v le /\ U32.v le + 2 <= U32.v lim /\ U32.v lim <= S.length (s ()));
      do_header b pos le res;
      let h1 = get () in
      let added () : GTot nat = U32.v (B.get h1 res 6) - U32.v (B.get h0 res 6) in
      let current () : GTot U32.t = B.get h1 res 5 in
      let remaining (hosts:nat) (close:U32.t) : prop =
        if added () <= hosts then
          header_fields (s ()) (U32.v le + 2) (U32.v lim) (U32.v fuel - 1) (hosts - added ()) (current ()) close
        else False in
      let next_fields (hosts:nat) : Lemma
        (forall (close:U32.t).
          B.get h0 res 7 == 0ul /\
          header_fields_tail (s ()) (U32.v pos) (U32.v le) (U32.v lim) (U32.v fuel - 1) hosts (prev ()) close ==>
          B.get h1 res 7 == 0ul /\ remaining hosts close)
        = let at_close (close:U32.t) : Lemma
            (requires B.get h0 res 7 == 0ul /\
              header_fields_tail (s ()) (U32.v pos) (U32.v le) (U32.v lim) (U32.v fuel - 1) hosts (prev ()) close)
            (ensures B.get h1 res 7 == 0ul /\ remaining hosts close)
            = assert (allowed_field (s ()) (U32.v pos) (U32.v le) (prev ()));
              assert (U32.v pos <= U32.v le /\ U32.v le + 2 <= U32.v lim /\ U32.v lim <= S.length (s ()));
              header_fields_tail_matches (s ()) (U32.v pos) (U32.v le) (U32.v lim) (U32.v fuel - 1)
                hosts (added ()) (prev ()) (current ()) close in
          FStar.Classical.forall_intro (FStar.Classical.move_requires at_close) in
      FStar.Classical.forall_intro next_fields;
      scan_headers b hend (U32.add le 2ul) res (U32.sub fuel 1ul);
      let h2 = get () in
      assert (B.as_seq h0 b == B.as_seq h1 b);
      let complete (hosts:nat) : Lemma
        (forall (close:U32.t).
          B.get h0 res 7 == 0ul /\
          header_fields (s ()) (U32.v pos) (U32.v lim) (U32.v fuel) hosts (prev ()) close ==>
          B.get h2 res 7 == 0ul /\ U32.v (B.get h2 res 6) == U32.v (B.get h0 res 6) + hosts /\
          B.get h2 res 5 == close)
        = let at_close (close:U32.t) : Lemma
            (requires B.get h0 res 7 == 0ul /\
              header_fields (s ()) (U32.v pos) (U32.v lim) (U32.v fuel) hosts (prev ()) close)
            (ensures B.get h2 res 7 == 0ul /\ U32.v (B.get h2 res 6) == U32.v (B.get h0 res 6) + hosts /\
              B.get h2 res 5 == close)
            = assert (B.get h1 res 7 == 0ul /\ remaining hosts close);
              assert (added () <= hosts);
              assert (header_fields (B.as_seq h1 b) (U32.v le + 2) (U32.v lim) (U32.v fuel - 1)
                (hosts - added ()) (current ()) close) in
          FStar.Classical.forall_intro (FStar.Classical.move_requires at_close) in
      FStar.Classical.forall_intro complete;
      assert (B.get h2 res 7 == 0ul ==>
        header_fields (B.as_seq h0 b) (U32.v pos) (U32.v lim) (U32.v fuel)
          (U32.v (B.get h2 res 6) - U32.v (B.get h0 res 6))
          (B.get h0 res 5) (B.get h2 res 5))
    end
  end
#pop-options

#push-options "--split_queries always"
noextract let literal_bytes (lit:Lit.ascii_string) =
  List.Tot.map Lit.u8_of_ascii_char (Lit.ascii_chars_of_ascii_string lit)

noextract let literal_byte (lit:Lit.ascii_string) (i:nat{i < List.Tot.length (literal_bytes lit)})
  : Lemma (S.index (Lit.u8s_of_ascii_string lit) i == List.Tot.index (literal_bytes lit) i)
  = FStar.Seq.Properties.lemma_seq_of_list_index (literal_bytes lit) i

noextract let literal_excludes_cr (lit:Lit.ascii_string)
  : Lemma (requires List.Tot.for_all (fun c -> c <> 13uy) (literal_bytes lit))
    (ensures forall (i:nat{i < S.length (Lit.u8s_of_ascii_string lit)}).
      S.index (Lit.u8s_of_ascii_string lit) i <> 13uy)
  = Http.Spec.forall_index (fun c -> c <> 13uy) (literal_bytes lit);
    let prove (i:nat{i < S.length (Lit.u8s_of_ascii_string lit)})
      : Lemma (S.index (Lit.u8s_of_ascii_string lit) i <> 13uy)
      = literal_byte lit i in
    FStar.Classical.forall_intro prove

noextract let request_line_literals ()
  : Lemma (
      S.length (Lit.u8s_of_ascii_string get_method) == 4 /\
      S.length (Lit.u8s_of_ascii_string head_method) == 5 /\
      S.length (Lit.u8s_of_ascii_string http_version) == 9 /\
      S.index (Lit.u8s_of_ascii_string get_method) 0 == 71uy /\
      S.index (Lit.u8s_of_ascii_string head_method) 0 == 72uy /\
      S.index (Lit.u8s_of_ascii_string http_version) 0 == 32uy /\
      (forall (i:nat{i < S.length (Lit.u8s_of_ascii_string get_method)}).
        S.index (Lit.u8s_of_ascii_string get_method) i <> 13uy) /\
      (forall (i:nat{i < S.length (Lit.u8s_of_ascii_string head_method)}).
        S.index (Lit.u8s_of_ascii_string head_method) i <> 13uy) /\
      (forall (i:nat{i < S.length (Lit.u8s_of_ascii_string http_version)}).
        S.index (Lit.u8s_of_ascii_string http_version) i <> 13uy))
  = assert_norm (literal_bytes get_method == [71uy; 69uy; 84uy; 32uy]);
    assert_norm (literal_bytes head_method == [72uy; 69uy; 65uy; 68uy; 32uy]);
    assert_norm (literal_bytes http_version == [32uy; 72uy; 84uy; 84uy; 80uy; 47uy; 49uy; 46uy; 49uy]);
    literal_byte get_method 0;
    literal_byte head_method 0;
    literal_byte http_version 0;
    assert_norm (List.Tot.for_all (fun c -> c <> 13uy) (literal_bytes get_method));
    literal_excludes_cr get_method;
    assert_norm (List.Tot.for_all (fun c -> c <> 13uy) (literal_bytes head_method));
    literal_excludes_cr head_method;
    assert_norm (List.Tot.for_all (fun c -> c <> 13uy) (literal_bytes http_version));
    literal_excludes_cr http_version

noextract let request_line_excludes_cr (s:S.seq U8.t) (meth:U32.t) (off len:nat)
  : Lemma (requires request_line s meth off len)
    (ensures forall (i:nat{i < off + len + 9}). S.index s i <> 13uy)
  = request_line_literals ();
    assert_norm (~(is_vis 13uy));
    let exclude (i:nat{i < off + len + 9}) : Lemma (S.index s i <> 13uy)
      = if i < off then begin
          if meth = 0ul then begin
            assert (off == 4);
            assert (S.index s i == S.index (Lit.u8s_of_ascii_string get_method) i)
          end else begin
            assert (off == 5);
            assert (S.index s i == S.index (Lit.u8s_of_ascii_string head_method) i)
          end
        end else if i < off + len then assert (is_vis (S.index s i))
        else assert (S.index s i == S.index (Lit.u8s_of_ascii_string http_version) (i - (off + len))) in
    FStar.Classical.forall_intro exclude

noextract let first_request_crlf_matches (s:S.seq U8.t) (meth:U32.t) (off len:nat)
  (hi:nat{hi <= S.length s}) (found:nat{found <= hi})
  : Lemma (requires request_line s meth off len /\ off + len + 11 <= hi /\
      (found < hi ==> found + 2 <= hi /\ crlf_at s found) /\
      (forall (p:nat{p < found /\ p + 2 <= hi}). ~(crlf_at s p)))
    (ensures found == off + len + 9)
  = let expected = off + len + 9 in
    request_line_excludes_cr s meth off len;
    if found < expected then assert (S.index s found <> 13uy)
    else if expected < found then assert (~(crlf_at s expected))

noextract let first_target_space_matches (s:S.seq U8.t) (meth:U32.t) (off len:nat)
  (hi:nat{off <= hi /\ hi <= S.length s}) (found:nat{off <= found /\ found <= hi})
  : Lemma (requires request_line s meth off len /\ off + len < hi /\
      (found < hi ==> S.index s found == 32uy) /\
      (forall (p:nat{off <= p /\ p < found}). S.index s p <> 32uy))
    (ensures found == off + len)
  = let expected = off + len in
    request_line_literals ();
    assert_norm (~(is_vis 32uy));
    if found < expected then assert (is_vis (S.index s found))
    else if expected < found then begin
      assert (S.index s expected == S.index (Lit.u8s_of_ascii_string http_version) 0);
      assert (S.index s expected <> 32uy)
    end

noextract let first_header_end_matches (s:S.seq U8.t) (consumed:nat) (found:nat{found <= S.length s})
  : Lemma (requires first_complete_head s consumed /\
      (found < S.length s ==> head_terminator s found) /\
      no_terminator_before s 0 (S.length s) found)
    (ensures found + 4 == consumed)
  = if found + 4 < consumed then assert (~(head_terminator s found))
    else if consumed < found + 4 then assert (~(head_terminator s (consumed - 4)))

noextract let request_line_selects_method (s:S.seq U8.t) (meth:U32.t) (off len:nat)
  : Lemma (requires request_line s meth off len)
    (ensures (meth == 0ul /\ off == 4 /\
      literal_matches s 0 (Lit.u8s_of_ascii_string get_method) 0 false) \/
      (meth == 1ul /\ off == 5 /\
       ~(literal_matches s 0 (Lit.u8s_of_ascii_string get_method) 0 false) /\
       literal_matches s 0 (Lit.u8s_of_ascii_string head_method) 0 false))
  = request_line_literals ();
    if meth = 1ul then
      assert (S.index s 0 == S.index (Lit.u8s_of_ascii_string head_method) 0)
noextract let field_step (s:S.seq U8.t) (lo:nat) (hi:nat{lo <= hi /\ hi <= S.length s})
  (fuel:pos) (hosts:nat) (before after:U32.t)
  (e:nat{lo <= e /\ e + 2 <= hi}) (n:nat{n <= hosts}) (next:U32.t) : prop =
  valid_field s lo e n before next /\ crlf_at s e /\
  header_fields s (e + 2) hi (fuel - 1) (hosts - n) next after

noextract let fields_have_non_cr_start (s:S.seq U8.t) (lo:nat) (hi:nat{lo < hi /\ hi <= S.length s})
  (fuel:nat) (hosts:nat) (before after:U32.t)
  : Lemma (requires header_fields s lo hi fuel hosts before after)
    (ensures S.index s lo <> 13uy)
  = assert (0 < fuel);
    let prove (e:nat{lo <= e /\ e + 2 <= hi}) (n:nat{n <= hosts}) (next:U32.t)
      : Lemma (field_step s lo hi fuel hosts before after e n next ==> S.index s lo <> 13uy)
      = let from_field () : Lemma (requires valid_field s lo e n before next)
          (ensures S.index s lo <> 13uy)
          = assert (lo < e);
            field_excludes_cr s lo e n before next in
        FStar.Classical.move_requires from_field () in
    FStar.Classical.forall_intro_3 prove

noextract let rec no_early_head_terminator_in_fields (s:S.seq U8.t) (lo:nat)
  (hi:nat{lo <= hi /\ hi + 2 <= S.length s}) (fuel:nat) (hosts:nat) (before after:U32.t)
  (p:nat{lo <= p /\ p + 2 < hi})
  : Lemma (requires header_fields s lo hi fuel hosts before after)
    (ensures ~(head_terminator s p))
    (decreases fuel)
  = assert (0 < fuel);
    let goal = ~(head_terminator s p) in
    let witness (e:nat{lo <= e /\ e + 2 <= hi}) (n:nat{n <= hosts}) (next:U32.t) =
      valid_field s lo e n before next /\ crlf_at s e /\
      header_fields s (e + 2) hi (fuel - 1) (hosts - n) next after in
    FStar.Classical.exists_elim goal #(e:nat{lo <= e /\ e + 2 <= hi})
      #(fun e -> exists (n:nat{n <= hosts}) (next:U32.t). witness e n next) () (fun e ->
        FStar.Classical.exists_elim goal #(n:nat{n <= hosts}) #(fun n -> exists (next:U32.t). witness e n next) () (fun n ->
          FStar.Classical.exists_elim goal #U32.t #(witness e n) () (fun next ->
            if p < e then field_excludes_cr s lo e n before next
            else if p = e then fields_have_non_cr_start s (e + 2) hi (fuel - 1) (hosts - n) next after
            else if p = e + 1 then assert (S.index s p == 10uy)
            else no_early_head_terminator_in_fields s (e + 2) hi (fuel - 1) (hosts - n) next after p)))

noextract let rec fields_end_in_crlf (s:S.seq U8.t) (lo:nat) (hi:nat{lo + 2 <= hi /\ hi <= S.length s})
  (fuel:nat) (hosts:nat) (before after:U32.t)
  : Lemma (requires header_fields s lo hi fuel hosts before after)
    (ensures crlf_at s (hi - 2))
    (decreases fuel)
  = assert (0 < fuel);
    let goal = crlf_at s (hi - 2) in
    let witness (e:nat{lo <= e /\ e + 2 <= hi}) (n:nat{n <= hosts}) (next:U32.t) =
      valid_field s lo e n before next /\ crlf_at s e /\
      header_fields s (e + 2) hi (fuel - 1) (hosts - n) next after in
    FStar.Classical.exists_elim goal #(e:nat{lo <= e /\ e + 2 <= hi})
      #(fun e -> exists (n:nat{n <= hosts}) (next:U32.t). witness e n next) () (fun e ->
        FStar.Classical.exists_elim goal #(n:nat{n <= hosts}) #(fun n -> exists (next:U32.t). witness e n next) () (fun n ->
          FStar.Classical.exists_elim goal #U32.t #(witness e n) () (fun next ->
            if e + 2 < hi then begin
              assert (e + 4 <= hi);
              fields_end_in_crlf s (e + 2) hi (fuel - 1) (hosts - n) next after
            end)))

noextract let grammar_has_first_complete_head (s:S.seq U8.t) (meth:U32.t) (off len:nat)
  (consumed:nat{consumed <= S.length s}) (close:U32.t)
  : Lemma (requires request_line s meth off len /\ header_section s (off + len + 9) consumed close)
    (ensures first_complete_head s consumed)
  = let e = off + len + 9 in
    let hi = consumed - 2 in
    reveal_opaque (`%header_section) (header_section s e consumed close);
    request_line_excludes_cr s meth off len;
    assert (e + 2 < hi);
    let earlier (p:nat{p < consumed - 4 /\ p + 4 <= S.length s})
      : Lemma (~(head_terminator s p))
      = if p < e then ()
        else if p = e then fields_have_non_cr_start s (e + 2) hi 100 1 0ul close
        else if p = e + 1 then assert (S.index s p == 10uy)
        else no_early_head_terminator_in_fields s (e + 2) hi 100 1 0ul close p in
    FStar.Classical.forall_intro earlier;
    fields_end_in_crlf s (e + 2) hi 100 1 0ul close
#pop-options

noextract type request_head = {
  method_code: U32.t;
  target_offset: nat;
  target_length: nat;
  consumed: nat;
  close: U32.t;
}

noextract let request_line_end (head:request_head) : nat =
  head.target_offset + head.target_length + 9

[@@"opaque_to_smt"]
noextract let request_head_grammar (s:S.seq U8.t) (head:request_head) : prop =
  head.consumed <= S.length s /\
  request_line s head.method_code head.target_offset head.target_length /\
  header_section s (request_line_end head) head.consumed head.close

noextract let request_head_fields (s:S.seq U8.t) (head:request_head)
  : Lemma (requires request_head_grammar s head)
    (ensures (if request_line_end head + 4 <= head.consumed && head.consumed <= S.length s then
       header_fields s (request_line_end head + 2) (head.consumed - 2) 100 1 0ul head.close
     else False))
  = reveal_opaque (`%request_head_grammar) (request_head_grammar s head);
    reveal_opaque (`%header_section)
      (header_section s (request_line_end head) head.consumed head.close)

noextract let align_request_fields (grammar live:S.seq U8.t) (head:request_head)
  (lo:nat) (hi:nat{lo <= hi /\ hi <= S.length live})
  : Lemma (requires request_head_grammar grammar head /\ grammar == live /\
      request_line_end head + 2 == lo /\ head.consumed == hi + 2)
    (ensures header_fields live lo hi 100 1 0ul head.close)
  = request_head_fields grammar head;
    assert (header_fields grammar lo hi 100 1 0ul head.close)

noextract let parse_matches_head (h:HS.mem) (res:resbuf) (head:request_head) : prop =
  B.get h res 0 == 1ul /\
  B.get h res 1 == head.method_code /\
  U32.v (B.get h res 2) == head.target_offset /\
  U32.v (B.get h res 3) == head.target_length /\
  U32.v (B.get h res 4) == head.consumed /\
  B.get h res 5 == head.close

inline_for_extraction let method_value (isget:bool) (get_value head_value:U32.t)
  : result:U32.t{result == (if isget then get_value else head_value)} =
  if isget then get_value else head_value

#push-options "--split_queries always --z3rlimit 400"
val parse : req:ibuf -> n:U32.t{B.length req = U32.v n /\ U32.v n <= 8192} -> res:resbuf
  -> Stack unit
     (requires fun h -> B.live h req /\ B.live h res /\ B.disjoint req res)
     (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer res) h0 h1 /\ ok_result h1 res n /\
       (let s = B.as_seq h0 req in
        let status = B.get h1 res 0 in
        let consumed = U32.v (B.get h1 res 4) in
        if status = 0ul then U32.v n < 8192 /\ no_complete_head s
        else if status = 4ul then consumed == 8192 /\ U32.v n == 8192 /\ no_complete_head s
        else (status == 1ul \/ status == 2ul \/ status == 3ul) /\ first_complete_head s consumed) /\
       (B.get h1 res 0 == 1ul ==>
         request_line (B.as_seq h0 req) (B.get h1 res 1) (U32.v (B.get h1 res 2)) (U32.v (B.get h1 res 3)) /\
         header_section (B.as_seq h0 req) (U32.v (B.get h1 res 2) + U32.v (B.get h1 res 3) + 9)
           (U32.v (B.get h1 res 4)) (B.get h1 res 5)) /\
       (forall (head:request_head). request_head_grammar (B.as_seq h0 req) head ==> parse_matches_head h1 res head))
let parse req n res =
  let start = get () in
  let s () : GTot (S.seq U8.t) = B.as_seq start req in
  let grammatical () : prop = exists (head:request_head). request_head_grammar (s ()) head in
  B.upd res 0ul 0ul; B.upd res 5ul 0ul; B.upd res 6ul 0ul; B.upd res 7ul 0ul;
  let hend = find_end req n 0ul in
  let first_head (head:request_head)
    : Lemma (requires request_head_grammar (s ()) head)
      (ensures U32.v hend + 4 == head.consumed /\ head.consumed <= U32.v n)
    = reveal_opaque (`%request_head_grammar) (request_head_grammar (s ()) head);
      grammar_has_first_complete_head (s ()) head.method_code head.target_offset head.target_length head.consumed head.close;
      first_header_end_matches (s ()) head.consumed (U32.v hend) in
  FStar.Classical.forall_intro (FStar.Classical.move_requires first_head);
  if hend = n then begin
    assert (~(grammatical ()));
    if n = 8192ul then (B.upd res 0ul 4ul; B.upd res 4ul n) else B.upd res 0ul 0ul
  end else begin
    let consumed = U32.add hend 4ul in
    let e = find_crlf req (U32.add hend 2ul) 0ul in   (* end of request line, e <= hend *)
    let first_line (head:request_head)
      : Lemma (requires request_head_grammar (s ()) head)
        (ensures U32.v e == request_line_end head /\ U32.v e <= U32.v hend)
      = reveal_opaque (`%request_head_grammar) (request_head_grammar (s ()) head);
        request_head_fields (s ()) head;
        assert (request_line_end head + 2 <= U32.v hend + 2);
        first_request_crlf_matches (s ()) head.method_code head.target_offset head.target_length
          (U32.v hend + 2) (U32.v e) in
    FStar.Classical.forall_intro (FStar.Classical.move_requires first_line);
    if U32.gt e hend then (assert (~(grammatical ())); B.upd res 0ul 2ul; B.upd res 4ul consumed) else
    let g, gl = LowStar.Literal.buf_len_of_literal "GET " in
    let isget = match_at req e 0ul g gl false in
    let hd, hl = LowStar.Literal.buf_len_of_literal "HEAD " in
    let ishead0 = match_at req e 0ul hd hl false in
    let ishead = (not isget) && ishead0 in
    let method_matches (head:request_head)
      : Lemma (requires request_head_grammar (s ()) head)
        (ensures (isget /\ head.method_code == 0ul /\ head.target_offset == 4) \/
          (ishead /\ head.method_code == 1ul /\ head.target_offset == 5))
      = reveal_opaque (`%request_head_grammar) (request_head_grammar (s ()) head);
        request_line_selects_method (s ()) head.method_code head.target_offset head.target_length;
        request_line_literals () in
    FStar.Classical.forall_intro (FStar.Classical.move_requires method_matches);
    if not (isget || ishead) then begin
      assert (~(grammatical ()));
      (* unknown method: 405 if it looks like a token followed by SP, else 400 *)
      let sp = find_byte req e 0ul 32uy in
      let tok = all_tchar req sp 0ul in
      if U32.gt sp 0ul && U32.lt sp e && tok
      then (B.upd res 0ul 3ul; B.upd res 4ul consumed)
      else (B.upd res 0ul 2ul; B.upd res 4ul consumed)
    end else begin
      assert ((isget ==> 4 <= U32.v e) /\ (~isget ==> 5 <= U32.v e));
      let toff = method_value isget 4ul 5ul in
      let sp = find_byte req e toff 32uy in
      let tlen = U32.sub sp toff in
      let vl, vn = LowStar.Literal.buf_len_of_literal " HTTP/1.1" in
      let vis = all_vis req sp toff in
      let proto = match_at req e sp vl vn false in
      let target_matches (head:request_head)
        : Lemma (requires request_head_grammar (s ()) head)
          (ensures U32.v toff == head.target_offset /\ U32.v tlen == head.target_length /\
            1 <= U32.v tlen /\ U32.v tlen <= 2048 /\
            sp <> e /\ vis /\ proto /\ U32.v sp + U32.v vn == U32.v e)
        = reveal_opaque (`%request_head_grammar) (request_head_grammar (s ()) head);
          assert (U32.v toff == head.target_offset);
          first_target_space_matches (s ()) head.method_code head.target_offset head.target_length
            (U32.v e) (U32.v sp) in
      FStar.Classical.forall_intro (FStar.Classical.move_requires target_matches);
      if sp = e || U32.lt tlen 1ul || U32.gt tlen 2048ul || not vis
         || not proto || U32.add sp vn <> e
      then (assert (~(grammatical ())); B.upd res 0ul 2ul; B.upd res 4ul consumed)
      else begin
        let before_headers = get () in
        assert (B.as_seq before_headers req == s ());
        assert (B.get before_headers res 5 == 0ul /\ B.get before_headers res 6 == 0ul /\
          B.get before_headers res 7 == 0ul);
        scan_headers req hend (U32.add e 2ul) res 100ul;
        let bad = B.index res 7ul in
        let hosts = B.index res 6ul in
        let scanned = get () in
        assert (B.get scanned res 7 == bad /\ B.get scanned res 6 == hosts);
        let fields_match (head:request_head)
          : Lemma (requires request_head_grammar (s ()) head)
            (ensures bad == 0ul /\ hosts == 1ul /\ B.get scanned res 5 == head.close)
          = assert (U32.v e == request_line_end head);
            assert (U32.v hend + 4 == head.consumed);
            assert (B.as_seq before_headers req == s ());
            align_request_fields (s ()) (B.as_seq before_headers req) head (U32.v e + 2) (U32.v hend + 2);
            assert (header_fields (B.as_seq before_headers req) (U32.v e + 2) (U32.v hend + 2)
              100 1 (B.get before_headers res 5) head.close);
            assert (B.get scanned res 7 == 0ul);
            assert (U32.v (B.get scanned res 6) == U32.v (B.get before_headers res 6) + 1);
            assert (B.get scanned res 5 == head.close) in
        FStar.Classical.forall_intro (FStar.Classical.move_requires fields_match);
        if bad <> 0ul || hosts <> 1ul then (assert (~(grammatical ())); B.upd res 0ul 2ul; B.upd res 4ul consumed)
        else begin
          let h = get () in
          reveal_opaque (`%header_section) (header_section (B.as_seq h req) (U32.v e) (U32.v consumed) (B.get h res 5));
          assert (header_section (B.as_seq h req) (U32.v e) (U32.v consumed) (B.get h res 5));
          assert (request_line (B.as_seq h req) (method_value isget 0ul 1ul) (U32.v toff) (U32.v tlen));
          B.upd res 1ul (method_value isget 0ul 1ul);
          B.upd res 2ul toff; B.upd res 3ul tlen; B.upd res 4ul consumed;
          B.upd res 0ul 1ul;
          let result = get () in
          assert (B.modifies (B.loc_buffer res) start result);
          assert (ok_result result res n);
          assert (U32.v e == U32.v toff + U32.v tlen + 9);
          assert (B.as_seq h req == s ());
          assert (first_complete_head (s ()) (U32.v (B.get result res 4)));
          assert (B.get result res 5 == B.get h res 5);
          assert (request_line (s ()) (B.get result res 1) (U32.v (B.get result res 2)) (U32.v (B.get result res 3)));
          assert (header_section (s ()) (U32.v (B.get result res 2) + U32.v (B.get result res 3) + 9)
            (U32.v (B.get result res 4)) (B.get result res 5));
          let exact_head (head:request_head)
            : Lemma (requires request_head_grammar (s ()) head)
              (ensures parse_matches_head result res head)
            = assert (B.get result res 0 == 1ul);
              assert (B.get result res 1 == head.method_code);
              assert (U32.v (B.get result res 2) == head.target_offset);
              assert (U32.v (B.get result res 3) == head.target_length);
              assert (U32.v (B.get result res 4) == head.consumed);
              assert (B.get result res 5 == head.close) in
          FStar.Classical.forall_intro (FStar.Classical.move_requires exact_head)
        end
      end
    end
  end
#pop-options
