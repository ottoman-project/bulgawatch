open HolKernel Parse boolLib bossLib arithmeticTheory wordsTheory wordsLib blastLib;
open pairTheory integerTheory integer_wordTheory arm8Theory CabacStepTheory;
val _ = new_theory "CabacValues";

(* SUBS sets the carry when the subtraction does not borrow. *)
Theorem carry_set:
  !(a:word64) b.
    (if w2n a + w2n (~b) + 1 < 18446744073709551616 then w2n a + w2n (~b) + 1
     else (w2n a + w2n (~b) + 1) MOD 18446744073709551616) <> w2n a + w2n (~b) + 1 <=>
    b <=+ a
Proof
  rpt gen_tac >>
  `w2n (~b) = 18446744073709551615 - w2n b` by
    (Cases_on `b` >> fs [word_1comp_n2w, dimword_64]) >>
  `w2n a < 18446744073709551616 /\ w2n b < 18446744073709551616` by
    metis_tac [w2n_lt, dimword_64] >>
  rw [WORD_LS] >> fs [] >>
  `(w2n a + (18446744073709551615 - w2n b) + 1) MOD 18446744073709551616 < 18446744073709551616` by
    simp [] >> decide_tac
QED
Theorem leading_zeros:
  !x:word64. x <> 0w ==> CountLeadingZeroBits x = 63 - LOG2 (w2n x)
Proof
  rpt strip_tac >> drule LOG2_w2n_lt >> simp_tac std_ss [dimindex_64] >> strip_tac >>
  `word_log2 x = n2w (LOG2 (w2n x))` by simp [word_log2_def] >>
  `w2i (n2w (LOG2 (w2n x)) : word64) = &LOG2 (w2n x)` by
    (irule w2i_n2w_pos >> simp [INT_MIN_def, dimindex_64]) >>
  asm_simp_tac std_ss [CountLeadingZeroBits_def, HighestSetBit_def, word_len_def, dimindex_64] >>
  `&64 - 1 - &LOG2 (w2n x) = &(63 - LOG2 (w2n x)) : int` by
    (`LOG2 (w2n x) <= 63` by decide_tac >> asm_simp_tac std_ss [GSYM INT_SUB] >> simp []) >>
  asm_rewrite_tac [NUM_OF_INT]
QED
Theorem slot_mask:
  !x:word64. ((word_ror x 58 && 0xffffffffffffffffw) && 63w) && 24w = (x >>> 58) && 24w
Proof
  BBLAST_TAC
QED
Theorem slot_small:
  !x:word64. w2n ((x >>> 58) && 24w) MOD 64 = w2n ((x >>> 58) && 24w)
Proof
  gen_tac >> `(x >>> 58) && 24w <+ 64w` by BBLAST_TAC >> fs [WORD_LO]
QED
Theorem narrowed_nonzero:
  !(r:word64) gap y.
    0x8000000000000000w <=+ r ==>
    (if (y && 0x7f80000000000000w) <=+ gap then r - (y && 0x7f80000000000000w)
     else (y && 0x7f80000000000000w)) <> 0w
Proof
  rpt gen_tac >> strip_tac >>
  `(y && 0x7f80000000000000w) <+ 0x8000000000000000w : word64` by BBLAST_TAC >>
  qabbrev_tac `c = y && 0x7f80000000000000w : word64` >> pop_assum kall_tac >>
  Cases_on `c <=+ gap` >> asm_rewrite_tac [] >> strip_tac
  >- (`r = c` by metis_tac [WORD_EQ_SUB_ZERO] >> metis_tac [WORD_NOT_LOWER])
  >- (fs [WORD_LS])
QED


Theorem small_count:
  !k. k < 64 ==> w2n (n2w k : word64) MOD 64 = k
Proof
  rpt strip_tac >> simp [dimword_64]
QED
Theorem log2_bounds:
  !x. 0 < x ==> 2 ** LOG2 x <= x /\ x < 2 ** SUC (LOG2 x)
Proof
  simp_tac std_ss [bitTheory.LOG2_def, logrootTheory.LOG]
QED
Theorem final_values:
  !r gap model (used:word64) r1 gap1 n picked v24 v28 v32 v36 v40 v44 v48 v52 v56 v60 v64 v72 v76 v80 v84.
    0x8000000000000000w <=+ r /\ decode_word r gap model = (r1,gap1,n,picked) /\
    v24 = (word_ror r 58 && 0xffffffffffffffffw) && 63w /\ v28 = v24 && 24w /\
    v32 = word_ror model (w2n v28 MOD 64) /\ v36 = v32 && 0x7f80000000000000w /\
    v40 = r - v36 /\ v44 = gap - v36 /\
    v48 = (if v36 <=+ gap then v40 else v36) /\ v52 = (if v36 <=+ gap then v44 else gap) /\
    v56 = word_ror model 23 /\ v60 = word_ror model 31 /\
    v64 = (if v36 <=+ gap then v56 else v60) /\
    v72 = n2w (CountLeadingZeroBits v48) /\ v76 = v48 << (w2n v72 MOD 64) /\
    v80 = v52 << (w2n v72 MOD 64) /\ v84 = used + v72 ==>
    picked = v64 /\ r1 = v76 /\ gap1 = v80 /\ used + n2w n = v84
Proof
  rpt gen_tac >> strip_tac >>
  `v28 = (r >>> 58) && 24w` by asm_rewrite_tac [slot_mask] >>
  `w2n v28 MOD 64 = w2n v28` by asm_rewrite_tac [slot_small] >>
  `v48 <> 0w` by
    (qspecl_then [`r`, `gap`, `v32`] mp_tac narrowed_nonzero >> asm_rewrite_tac []) >>
  `CountLeadingZeroBits v48 = 63 - LOG2 (w2n v48)` by metis_tac [leading_zeros] >>
  `63 - LOG2 (w2n v48) < 64` by decide_tac >>
  qabbrev_tac `k = 63 - LOG2 (w2n v48)` >>
  `v72 = n2w k` by metis_tac [] >>
  `w2n v72 MOD 64 = k` by
    (pop_assum (fn th => rewrite_tac [th]) >> match_mp_tac small_count >> first_assum ACCEPT_TAC) >>
  `word_ror model (if v36 <=+ gap then 23 else 31) = v64` by
    (qpat_x_assum `v64 = _` SUBST1_TAC >> qpat_x_assum `v60 = _` SUBST1_TAC >>
     qpat_x_assum `v56 = _` SUBST1_TAC >> Cases_on `v36 <=+ gap` >> pop_assum (fn th => rewrite_tac [th])) >>
  `v32 = word_ror model (w2n v28)` by
    (qpat_x_assum `v32 = _` SUBST1_TAC >> qpat_x_assum `w2n v28 MOD 64 = _` SUBST1_TAC >> REFL_TAC) >>
  `decode_word r gap model = (v48 << k, v52 << k, k, v64)` by
    (simp_tac bool_ss [decode_word_def, LET_THM] >>
     qpat_x_assum `v28 = _ >>> 58 && _` (fn th => rewrite_tac [SYM th]) >>
     pop_assum (fn th => rewrite_tac [SYM th]) >>
     EVERY (map (fn q => qpat_x_assum q (fn th => rewrite_tac [SYM th]))
       [`v36 = _`, `v40 = _`, `v44 = _`, `v48 = _`, `v52 = _`]) >>
     qpat_x_assum `_ = v64` (fn th => rewrite_tac [th]) >>
     qpat_x_assum `Abbrev (k = _)` (fn th =>
       rewrite_tac [SYM (REWRITE_RULE [markerTheory.Abbrev_def] th)])) >>
  qpat_x_assum `decode_word _ _ _ = (r1,_)` mp_tac >>
  pop_assum (fn th => rewrite_tac [th, PAIR_EQ]) >> strip_tac >>
  qpat_x_assum `v84 = _` SUBST1_TAC >> qpat_x_assum `v80 = _` SUBST1_TAC >>
  qpat_x_assum `v76 = _` SUBST1_TAC >> qpat_x_assum `w2n v72 MOD 64 = _` SUBST1_TAC >>
  qpat_x_assum `v72 = n2w k` SUBST1_TAC >>
  rpt (first_x_assum (fn th => if is_eq (concl th) andalso mem (fst (dest_var (rhs (concl th)))) ["r1","gap1","n","picked"]
    then SUBST1_TAC (SYM th) else NO_TAC)) >>
  rewrite_tac []
QED
Theorem normalized_nonzero:
  !w:word64. 0 < w2n w ==> w << (63 - LOG2 (w2n w)) <> 0w
Proof
  rpt strip_tac >>
  qabbrev_tac `x = w2n w` >> qabbrev_tac `l = LOG2 x` >>
  `2 ** l <= x /\ x < 2 ** SUC l` by metis_tac [log2_bounds] >>
  `w = n2w x` by metis_tac [n2w_w2n] >>
  `l < 64` by (`x < 2 ** 64` by metis_tac [w2n_lt, dimword_64, EVAL ``2n ** 64``] >>
    `2 ** l < 2 ** 64` by metis_tac [LESS_EQ_LESS_TRANS] >> metis_tac [logrootTheory.LT_EXP_ISO, DECIDE ``1n < 2``]) >>
  `SUC l + (63 - l) = 64` by decide_tac >>
  `x * 2 ** (63 - l) < 2 ** 64` by
    metis_tac [EXP_ADD, LT_MULT_RCANCEL, ZERO_LT_EXP, DECIDE ``0n < 2``] >>
  `0 < x * 2 ** (63 - l)` by metis_tac [ZERO_LESS_MULT, ZERO_LT_EXP, DECIDE ``0n < 2``] >>
  `n2w (x * 2 ** (63 - l)) = 0w : word64` by metis_tac [word_lsl_n2w, WORD_MUL_LSL, word_mul_n2w, MULT_COMM] >>
  `(x * 2 ** (63 - l)) MOD dimword (:64) = 0` by metis_tac [n2w_11, ZERO_MOD, ZERO_LT_dimword] >>
  metis_tac [LESS_MOD, dimword_64, EVAL ``2n ** 64``, prim_recTheory.LESS_REFL]
QED
Theorem range_kept:
  !r gap model r1 gap1 n picked.
    0x8000000000000000w <=+ r /\ decode_word r gap model = (r1,gap1,n,picked) ==> r1 <> 0w
Proof
  rpt gen_tac >> simp_tac bool_ss [decode_word_def, LET_THM, PAIR_EQ] >> strip_tac >>
  qpat_x_assum `_ = r1` (SUBST1_TAC o SYM) >>
  qmatch_goalsub_abbrev_tac `w << _` >>
  `w <> 0w` by (qunabbrev_tac `w` >> irule narrowed_nonzero >> asm_rewrite_tac []) >>
  pop_assum mp_tac >> rpt (pop_assum kall_tac) >> strip_tac >>
  `0 < w2n w` by metis_tac [w2n_eq_0, NOT_ZERO_LT_ZERO] >>
  irule normalized_nonzero >> asm_rewrite_tac []
QED
val _ = export_theory();
