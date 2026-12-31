open HolKernel Parse boolLib bossLib arithmeticTheory listTheory wordsTheory wordsLib blastLib intLib;
open integerTheory integer_wordTheory YugoExecTheory YugoExecLibTheory YugoExportTheory;
open CabacReferenceTheory CabacWindowTheory;
val _ = new_theory "CabacRefillReference";

Definition refilled_def:
  refilled (limit:word64) gap used cursor (word:word64) =
    if limit <+ used then (refill_word gap word (cursor + used), 0w, cursor + used)
    else (gap, used, cursor)
End
Theorem load_runs:
  !data i word. i + 8 <= LENGTH data /\ i < 2 ** 63 ==>
    (y_core_2eload_5fbe_3d53dcbc481b_exec_runs data (n2w i) word <=>
     word = ygx_bytes_word (TAKE 8 (DROP i data)))
Proof
  rpt strip_tac >>
  `ygx_value T (n2w i : word64) = &i` by asm_simp_tac bool_ss [ygx_value_def, small_int] >>
  `(ygx_load_bytes T data (&i) : word64 ygx_result) = YgxOk (ygx_bytes_word (TAKE 8 (DROP i data)))` by
    (mp_tac (INST_TYPE [alpha |-> ``:64``] (Q.SPECL [`T`, `data`, `i`] ygx_load_bytes_ok)) >>
     asm_simp_tac std_ss [dimindex_64, LET_THM]) >>
  asm_simp_tac bool_ss [DB.fetch "YugoExport" "y_core_2eload_5fbe_3d53dcbc481b_exec_runs_eq",
    DB.fetch "YugoExec" "ygx_result_11"] >> metis_tac []
QED
Theorem shift_bound:
  !x:word64. w2n (x && 7w) < 64n
Proof
  gen_tac >> `x && 7w <+ 64w` by BBLAST_TAC >> pop_assum mp_tac >>
  simp_tac std_ss [WORD_LO, w2n_n2w, dimword_64]
QED
Theorem refill_reference:
  !limit gap used cursor data word.
    (limit <+ used ==> w2n (cursor + used) DIV 8 + 8 <= LENGTH data /\
      word = ygx_bytes_word (TAKE 8 (DROP (w2n (cursor + used) DIV 8) data))) ==>
    y_step_2ereserve_5fref_exec_runs gap used cursor data limit (refilled limit gap used cursor word)
Proof
  rpt strip_tac >> `3n < 64n /\ 9n < 64n` by simp_tac arith_ss [] >>
  `ygx_value F used <= ygx_value F limit <=> ~(limit <+ used)` by
    simp [ygx_value_def, WORD_LO, NOT_LESS] >>
  asm_simp_tac bool_ss [y_step_2ereserve_5fref_exec_runs_eq, refilled_def] >>
  Cases_on `limit <+ used` >> full_simp_tac bool_ss [] >>
  qabbrev_tac `place = cursor + used` >>
  `w2n (place && 7w) < 64n` by rewrite_tac [shift_bound] >>
  `w2n (place && 7w) MOD 64 = w2n (place && 7w)` by asm_simp_tac bool_ss [LESS_MOD] >>
  `place >>> 3 = n2w (w2n place DIV 8)` by
    (rewrite_tac [GSYM w2n_11, w2n_lsr] >>
     `w2n place DIV 8 < 18446744073709551616` by
       (irule LESS_EQ_LESS_TRANS >> qexists_tac `w2n place` >>
        simp [DIV_LESS_EQ] >> metis_tac [w2n_lt, dimword_64]) >>
     asm_simp_tac std_ss [w2n_n2w, dimword_64]) >>
  `w2n place DIV 8 < 2 ** 63` by
    (`w2n place < 18446744073709551616` by metis_tac [w2n_lt, dimword_64] >>
     simp [DIV_LT_X]) >>
  `!k. (ygx_cast F T F (n2w k : word64) : word64 ygx_result) = YgxOk (n2w k)` by
    simp [ygx_cast_def, ygx_value_def, i2w_num] >>
  `!(a:word64). ygx_shift F F F a (place && 7w) = YgxOk (a << w2n (place && 7w))` by
    (gen_tac >> `place && 7w = n2w (w2n (place && 7w))` by rewrite_tac [n2w_w2n] >>
     metis_tac [shift_left]) >>
  asm_simp_tac bool_ss [shift_right, add_wraps, load_runs, UNWIND_THM1, UNWIND_THM2,
    DB.fetch "YugoExec" "ygx_result_11", refill_word_def]
QED
val _ = export_theory();
