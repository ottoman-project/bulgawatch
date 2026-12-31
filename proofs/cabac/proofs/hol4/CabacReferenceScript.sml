open HolKernel Parse boolLib bossLib arithmeticTheory listTheory wordsTheory integerTheory integer_wordTheory blastLib;
open YugoExportTheory YugoExecTheory YugoExecLibTheory;
open CabacSpecTheory CabacAlgTheory CabacStepTheory;
val _ = new_theory "CabacReference";

Theorem small_int:
  !n. n < 2 ** 63 ==> w2i (n2w n : word64) = &n
Proof
  rpt strip_tac >> irule w2i_n2w_pos >> fs [wordsTheory.INT_MIN_def, dimindex_64]
QED
Theorem i2w_num:
  !n. i2w (&n) = n2w n : 'a word
Proof
  simp [i2w_pos]
QED
Theorem cast_same:
  !(x:word64). (ygx_cast F t F x : word64 ygx_result) = YgxOk x
Proof
  simp [ygx_cast_def, ygx_value_def, i2w_num]
QED
Theorem cast_byte:
  !(x:word64). (ygx_cast F t F x : word8 ygx_result) = YgxOk (w2w x)
Proof
  simp [ygx_cast_def, ygx_value_def, i2w_num, w2w_def]
QED
Theorem cast_count:
  !k. k < 64 ==> (ygx_cast T F T (n2w k : word64) : word64 ygx_result) = YgxOk (n2w k)
Proof
  rpt strip_tac >> `w2i (n2w k : word64) = &k` by (irule small_int >> simp []) >>
  simp [ygx_cast_def, ygx_value_def, i2w_num, ygx_fits_def, dimindex_64]
QED
Theorem i2w_minus:
  !n. i2w (-&n) = -(n2w n) : 'a word
Proof
  gen_tac >> Cases_on `n = 0` >- simp [i2w_def] >>
  `-&n < 0 : int` by simp [] >>
  asm_simp_tac bool_ss [i2w_def, INT_NEGNEG, NUM_OF_INT]
QED
Theorem sub_wraps:
  !(a:word64) b. ygx_sub F F a b = YgxOk (a - b)
Proof
  simp_tac bool_ss [ygx_sub_def, ygx_checked_def, ygx_value_def, int_sub, GSYM word_i2w_add,
        i2w_num, i2w_minus, word_sub_def, n2w_w2n]
QED
Theorem add_wraps:
  !(a:word64) b. ygx_add F F a b = YgxOk (a + b)
Proof
  simp [ygx_add_def, ygx_checked_def, ygx_value_def, GSYM word_i2w_add, i2w_num]
QED
Theorem shift_right:
  !(a:word64) k. k < 64 ==> ygx_shift T F F a (n2w k : word64) = YgxOk (a >>> k)
Proof
  simp [ygx_shift_def, ygx_value_def, dimindex_64, dimword_64]
QED
Theorem shift_left:
  !(a:word64) k. k < 64 ==> ygx_shift F F F a (n2w k : word64) = YgxOk (a << k)
Proof
  simp [ygx_shift_def, ygx_value_def, dimindex_64, dimword_64]
QED
Theorem value_ge:
  !(a:word64) b. ygx_value F a >= ygx_value F b <=> b <=+ a
Proof
  simp [ygx_value_def, int_ge, WORD_LS]
QED
Theorem rotate_runs:
  !x k v. y_core_2erotate_5fright_ac33f8256b1c_exec_runs x k v <=> v = word_ror x (w2n k)
Proof
  simp [y_core_2erotate_5fright_ac33f8256b1c_exec_runs_eq] >> metis_tac []
QED
Theorem count_runs:
  !x v. x <> 0w ==>
    (y_core_2eleading_5fzeros_e8e996a40b23_exec_runs x v <=> v = n2w (63 - LOG2 (w2n x)))
Proof
  simp [y_core_2eleading_5fzeros_e8e996a40b23_exec_runs_eq, ygx_leading_zeros_def, i2w_num,
        ygx_bind_def, dimindex_64] >> metis_tac []
QED

Theorem span_index_runs:
  !index (states:word8 list). index < LENGTH states /\ LENGTH states < 2 ** 63 ==>
    ygx_span_index (ygx_span_range states) (ygx_value T (n2w index : word64)) = YgxOk (&index)
Proof
  rpt strip_tac >> `index < 2 ** 63` by metis_tac [LESS_TRANS] >>
  asm_simp_tac bool_ss [ygx_value_def, small_int] >>
  asm_simp_tac bool_ss [ygx_span_index_def, ygx_span_range_def, INT_LT, INT_LE, ZERO_LESS_EQ,
    INT_ADD_LID]
QED

Theorem reference_runs:
  !range gap used index model states.
    index < LENGTH states /\ LENGTH states < 2 ** 63 /\
    decode_word range gap model = (range1, gap1, n, picked) /\ range1 <> 0w ==>
    y_step_2edecode_5fbin_5fref_exec_runs range gap used (n2w index) model states
      (picked, range1, gap1, used + n2w n, LUPDATE (w2w picked) index states)
Proof
  rpt strip_tac >>
  full_simp_tac bool_ss [decode_word_def, LET_THM, pairTheory.PAIR_EQ] >>
  qabbrev_tac `cut = word_ror model (w2n (range >>> 58 && 24w)) && 0x7f80000000000000w` >>
  `!k. 63 - k < 64 : num` by (gen_tac >> decide_tac) >>
  `58 < 64 : num` by decide_tac >>
  `w2n (23w:word64) = 23 /\ w2n (31w:word64) = 31` by simp [] >>
  Cases_on `cut <=+ gap` >> full_simp_tac bool_ss []
  >| [`range - cut <> 0w` by metis_tac [ZERO_SHIFT], `cut <> 0w` by metis_tac [ZERO_SHIFT]] >>
  rpt (qpat_x_assum `_ = range1` (SUBST_ALL_TAC o SYM)) >>
  rpt (qpat_x_assum `_ = gap1` (SUBST_ALL_TAC o SYM)) >>
  rpt (qpat_x_assum `_ = picked` (SUBST_ALL_TAC o SYM)) >>
  rpt (qpat_x_assum `_ = n` (SUBST_ALL_TAC o SYM)) >>
  asm_simp_tac bool_ss [y_step_2edecode_5fbin_5fref_exec_runs_eq, shift_right, shift_left,
    cast_same, cast_byte, cast_count, rotate_runs, value_ge, sub_wraps, add_wraps, count_runs,
    ygx_set_ok, span_index_runs, DB.fetch "YugoExec" "ygx_result_11", UNWIND_THM1, UNWIND_THM2, ygx_bind_def]
QED
val _ = export_theory();
