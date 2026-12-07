module Tls.PqcConn

open FStar.HyperStack.ST
module B = LowStar.Buffer
module S = FStar.Seq
module U32 = FStar.UInt32
module Conn = Tls.Conn
module Pqc = Tls.PqcServer
open Tls.Util
open Tls.State

#set-options "--fuel 1 --ifuel 1 --z3rlimit 300 --split_queries always"

(* The public hybrid path handles only phase 0. The usual verified record
   dispatcher processes compatibility CCS, Finished, and application data. *)
let input_hello (st:stb) (tr:trb) (chain:ibuf) (clen:U32.t{U32.v clen = B.length chain /\ U32.v clen <= 12000})
    (key:ibuf{B.length key = 32}) (random:ibuf{B.length random = 128})
    (inp:ibuf) (inlen:U32.t{U32.v inlen = B.length inp})
    (out:ibuf{B.length out = 20480}) (res:Conn.resb)
  : Stack unit
      (requires fun h -> phase_at h st == 0uy /\
        B.live h st /\ B.live h tr /\ B.live h chain /\ B.live h key /\ B.live h random /\
        B.live h inp /\ B.live h out /\ B.live h res /\
        B.disjoint st tr /\ B.disjoint st chain /\ B.disjoint st key /\ B.disjoint st random /\
        B.disjoint st inp /\ B.disjoint st out /\ B.disjoint st res /\
        B.disjoint tr chain /\ B.disjoint tr key /\ B.disjoint tr random /\ B.disjoint tr inp /\
        B.disjoint tr out /\ B.disjoint tr res /\ B.disjoint chain key /\ B.disjoint chain random /\
        B.disjoint chain out /\ B.disjoint chain res /\ B.disjoint key random /\ B.disjoint key out /\
        B.disjoint key res /\ B.disjoint random inp /\ B.disjoint random out /\ B.disjoint random res /\
        B.disjoint inp out /\ B.disjoint inp res /\ B.disjoint out res)
      (ensures fun h0 _ h1 -> B.modifies (B.loc_union (B.loc_union (B.loc_buffer st) (B.loc_buffer tr))
          (B.loc_union (B.loc_buffer out) (B.loc_buffer res))) h0 h1 /\
        Conn.result_bounds (B.as_seq h1 res) (U32.v inlen) 0 /\
        Conn.handshake_input_result h0 h1 st (B.as_seq h0 inp) res /\
        (Conn.incomplete_record (B.as_seq h0 inp) ==>
          B.get h1 res 0 == 0ul /\ B.get h1 res 1 == 0ul /\
          B.get h1 res 2 == 0ul /\ B.get h1 res 3 == 0ul) /\
        (B.get h1 res 0 == 0ul ==> B.as_seq h1 st == B.as_seq h0 st /\
          B.as_seq h1 tr == B.as_seq h0 tr /\ B.as_seq h1 out == B.as_seq h0 out) /\
        (B.get h1 res 0 <> 0ul /\ B.get h1 res 3 == 0ul ==>
          5 <= U32.v inlen /\
          (let wire = B.as_seq h0 inp in
           let consumed = U32.v (B.get h1 res 0) in
           consumed == 5 + read_be16 wire 3 /\ 9 <= consumed /\ consumed <= 4105 /\
           S.index wire 0 == 22uy /\ S.index wire 5 == 1uy /\ read_be24 wire 6 == consumed - 9 /\
           Pqc.completed_hybrid_flight (B.as_seq h1 st) (B.get h0 st (U32.v o_aesok) = 1uy)
             (S.slice wire 5 consumed) (B.as_seq h0 random) (B.as_seq h0 chain) (B.as_seq h0 key)
             (transcript h1 st tr) (S.slice (B.as_seq h1 out) 0 (U32.v (B.get h1 res 1)))))) =
  let entry = get () in
  if U32.lt inlen 5ul then Conn.set_res res 0ul 0ul 0ul 0ul
  else begin
    let rtype = B.index inp 0ul in
    let rlen = rd16 inp 3ul in
    if U32.gt rlen 16640ul then Conn.fatal st 22uy out res inlen
    else if U32.lt (U32.sub inlen 5ul) rlen then Conn.set_res res 0ul 0ul 0ul 0ul
    else begin
      let consumed = U32.add 5ul rlen in
      if rtype = 21uy then Conn.set_res res consumed 0ul 0ul 2ul
      else if rtype <> 22uy || U32.lt rlen 4ul || U32.gt rlen 4100ul then Conn.fatal st 10uy out res consumed
      else begin
        let mt = B.index inp 5ul in
        let length = rd24 inp 6ul in
        if mt <> 1uy || length <> U32.sub rlen 4ul then Conn.fatal st 50uy out res consumed
        else begin
          push_frame ();
          let ad = B.alloca 0uy 2ul in
          let client = B.sub inp 5ul rlen in
          let written = Pqc.build_hybrid_flight st tr chain clen key random client rlen out ad in
          let error_code = B.index ad 0ul in
          let flight = get () in
          pop_frame ();
          if written = 0ul then Conn.fatal st error_code out res consumed
          else begin
            Conn.set_res res consumed written 0ul 0ul;
            let after = get () in
            assert (B.as_seq after st == B.as_seq flight st /\ transcript after st tr == transcript flight st tr /\
              B.as_seq after out == B.as_seq flight out /\
              B.as_seq flight client == S.slice (B.as_seq entry inp) 5 (U32.v consumed))
          end
        end
      end
    end
  end
