open HolKernel Parse boolLib bossLib arithmeticTheory listTheory pairTheory wordsTheory wordsLib integerTheory integer_wordTheory intLib;
open YugoTypesTheory YugoExportTheory YugoExecTheory YugoExecLibTheory;
open CabacSpecTheory CabacAlgTheory CabacStepTheory CabacStreamTheory CabacReferenceTheory CabacCacheTheory;
open CabacEngineRefillTheory CabacBypassTheory CabacReadTheory CabacStartTheory CabacIntervalTheory CabacShiftTheory;
val _ = new_theory "CabacChoose";
val _ = intLib.deprecate_int ();
val flip = rpt gen_tac >> rewrite_tac [FST, SND] >> MATCH_ACCEPT_TAC EQ_SYM_EQ;

Theorem word_wide:
  !w:word32. (ygx_cast F T T w : word64 ygx_result) = YgxOk (n2w (w2n w))
Proof
  gen_tac >> assume_tac (REWRITE_RULE [dimword_32] (Q.SPEC `w` (INST_TYPE [``:'a`` |-> ``:32``] w2n_lt))) >>
  `w2n w < 2 ** 63` by (simp_tac std_ss [] >> decide_tac) >>
  asm_simp_tac bool_ss [ygx_cast_def, LET_THM, ygx_value_def, i2w_num, fits_int, dimindex_64]
QED
Theorem plain_sub:
  !(a:word32) b. ygx_sub F F a b = YgxOk (a - b)
Proof
  simp_tac bool_ss [ygx_sub_def, ygx_checked_def, ygx_value_def, integerTheory.int_sub, GSYM word_i2w_add, i2w_num, i2w_minus, word_sub_def, n2w_w2n]
QED
Theorem plain_right:
  (!a:word8. ygx_shift T F F a (1w : word8) = YgxOk (a >>> 1)) /\ (!a:word32. ygx_shift T F F a (6w : word32) = YgxOk (a >>> 6))
Proof
  conj_tac >> gen_tac >> simp_tac (srw_ss()) [ygx_shift_def, ygx_value_def, LET_THM]
QED
Theorem context_parts:
  !c. c.pStateIdx < 64 /\ c.valMPS < 2 ==>
    w2n (context_byte c) = 2 * c.pStateIdx + c.valMPS /\ w2n (context_byte c && 1w) = c.valMPS /\ w2n (context_byte c >>> 1) = c.pStateIdx
Proof
  gen_tac >> strip_tac >> rewrite_tac [context_byte_def] >>
  `2 * c.pStateIdx + c.valMPS < 256` by decide_tac >>
  `(1w : word8) = n2w (2 ** 1 - 1)` by EVAL_TAC >> pop_assum SUBST1_TAC >>
  `(2 * c.pStateIdx + c.valMPS) MOD 2 = c.valMPS /\ (2 * c.pStateIdx + c.valMPS) DIV 2 = c.pStateIdx /\ c.valMPS < 256` by
    (`2 * c.pStateIdx = c.pStateIdx * 2` by decide_tac >> pop_assum SUBST1_TAC >>
     asm_simp_tac bool_ss [MOD_MULT, DIV_MULT] >> decide_tac) >>
  asm_simp_tac std_ss [WORD_AND_EXP_SUB1, w2n_lsr, w2n_n2w, dimword_8]
QED
Theorem range_column:
  !w:word32. w2n ((w >>> 6) && 3w) = (w2n w DIV 64) MOD 4
Proof
  gen_tac >> `(w >>> 6) = n2w (w2n (w >>> 6))` by rewrite_tac [n2w_w2n] >> pop_assum SUBST1_TAC >>
  `(3w : word32) = n2w (2 ** 2 - 1)` by EVAL_TAC >> pop_assum SUBST1_TAC >>
  rewrite_tac [WORD_AND_EXP_SUB1, w2n_n2w, dimword_32, w2n_lsr] >>
  `(w2n w DIV 2 ** 6) MOD 2 ** 2 < 4294967296` by
    (match_mp_tac LESS_TRANS >> qexists_tac `2 ** 2` >> rewrite_tac [MATCH_MP MOD_LESS (Q.SPEC `2` two_positive)] >> simp_tac std_ss []) >>
  full_simp_tac std_ss []
QED
Theorem small_widened:
  !l. l < 256 ==> (w2w (n2w l : word8) : word32) = n2w l /\ w2n (n2w l : word32) = l
Proof
  rpt strip_tac >> `l < 4294967296` by decide_tac >> asm_simp_tac std_ss [w2w_def, w2n_n2w, dimword_8, dimword_32]
QED
Theorem scaled_range:
  !(w:word32) k. w2n w * 2 ** k < 512 ==> w2n (w << k) = w2n w * 2 ** k
Proof
  rpt strip_tac >> rewrite_tac [lsl_value] >> match_mp_tac LESS_MOD >> match_mp_tac LESS_TRANS >> qexists_tac `512` >>
  asm_rewrite_tac [] >> simp_tac std_ss []
QED
Theorem zeros_of:
  !l. 2 <= l /\ l <= 240 ==> ygx_leading_zeros (n2w l : word32) = 31 - LOG2 l
Proof
  rpt strip_tac >> `l < 256` by decide_tac >> imp_res_tac small_widened >>
  `(n2w l : word32) <> 0w` by (strip_tac >> `l = 0` by metis_tac [word_0_n2w] >> decide_tac) >>
  asm_simp_tac std_ss [ygx_leading_zeros_def, dimindex_32]
QED
Theorem engine_less:
  !data e p d b (w:word64) (x:word32) r. engine_reads data e p d /\ b <= d.offset /\ w2n w = b * 2 ** 32 /\ w2n x = r ==>
    engine_reads data (y_cabac_2eEngine_mk x (y_cabac_2eEngine_field_offset_5f e - w) (y_cabac_2eEngine_field_available_5f e)) p
      <| range := r; offset := d.offset - b; position := d.position |>
Proof
  rewrite_tac [engine_reads_def, engine_has_def] >> rpt strip_tac >> qexists_tac `k` >> rewrite_tac [engine_fields] >>
  imp_res_tac cached_compare >> `~(d.offset < b)` by asm_rewrite_tac [NOT_LESS] >>
  `~(w2n (y_cabac_2eEngine_field_offset_5f e) < b * 2 ** 32)` by asm_rewrite_tac [] >>
  `w2n w <= w2n (y_cabac_2eEngine_field_offset_5f e)` by (asm_rewrite_tac [] >> full_simp_tac bool_ss [NOT_LESS]) >>
  imp_res_tac sub_value >> imp_res_tac cached_sub >> asm_simp_tac (srw_ss()) [] >> full_simp_tac std_ss []
QED
Theorem interval_runs:
  !data e p d c bin x off n c1.
    engine_reads data e p d /\ valid_decoder d /\ c.pStateIdx < 64 /\ c.valMPS < 2 /\ split d c = (bin, x, off, n, c1) ==>
    ?e'. (!r. y_cabac_2eEngine_2einterval_exec_runs e (context_byte c) r <=>
              r = (y_cabac_2eDecision_mk (n2w bin) (n2w n), e', context_byte c1)) /\
         engine_reads data e' p <| range := x * 2 ** n; offset := off; position := p |> /\
         y_cabac_2eEngine_field_available_5f e' = y_cabac_2eEngine_field_available_5f e
Proof
  rpt strip_tac >> qpat_x_assum `valid_decoder _` (strip_assume_tac o REWRITE_RULE [valid_decoder_def]) >>
  imp_res_tac engine_position >> qpat_x_assum `d.position = p` (SUBST_ALL_TAC o GSYM) >>
  imp_res_tac engine_range >> imp_res_tac context_parts >> imp_res_tac next_entry >>
  first_assum (assume_tac o MATCH_MP engine_compare) >>
  qspecl_then [`c`, `d.range`] mp_tac mps_left >> asm_rewrite_tac [LET_THM] >> BETA_TAC >> strip_tac >>
  qpat_x_assum `split _ _ = _` mp_tac >> rewrite_tac [split_def, LET_THM] >> BETA_TAC >>
  qabbrev_tac `w = y_cabac_2eEngine_field_range_5f e` >> qabbrev_tac `q = (d.range DIV 64) MOD 4` >>
  `q < 4` by (qunabbrev_tac `q` >> simp_tac std_ss []) >>
  `w2n ((w >>> 6) && 3w) = q` by (qunabbrev_tac `q` >> asm_rewrite_tac [range_column]) >>
  `EL (c.pStateIdx * 4 + q) lps_table = n2w (lps_of c q)` by (match_mp_tac lps_entry >> asm_rewrite_tac []) >>
  qabbrev_tac `l = lps_of c q` >> qabbrev_tac `N = 2 * c.pStateIdx + c.valMPS` >>
  `N < 128` by (qunabbrev_tac `N` >> decide_tac) >>
  `l < 256 /\ 128 <= d.range - l /\ d.range - l < 512 /\ l <= d.range` by decide_tac >> imp_res_tac small_widened >>
  `w2n (w - n2w l) = d.range - l` by (`w2n (n2w l : word32) <= w2n w` by asm_rewrite_tac [] >> imp_res_tac sub_value >> asm_rewrite_tac []) >>
  `w2n ((w2w (w - n2w l) : word64) << 32) = (d.range - l) * 2 ** 32` by
    (`w2n (w - n2w l) < 512` by asm_rewrite_tac [] >> imp_res_tac range_word >> asm_rewrite_tac []) >>
  `c.pStateIdx < 2 ** 63 /\ 4n < 2 ** 63 /\ c.pStateIdx * 4 < 2 ** 63 /\ c.pStateIdx * 4 + q < 2 ** 63 /\ c.pStateIdx * 4 + q < 256 /\
   2n < 2 ** 63 /\ N < 2 ** 63 /\ 2 * N < 2 ** 63 /\ 2 * N < 256 /\ 2 * N + 1 < 2 ** 63 /\ 2 * N + 1 < 256` by (simp_tac std_ss [] >> decide_tac) >>
  `w2n (256w : word32) = 256 /\ 0n < 2 ** 32 /\ 1n < 2 ** 32 /\ 0n < 32 /\ 1n < 32 /\ 1n < 2 ** 63` by EVAL_TAC >>
  asm_simp_tac bool_ss [interval_eq, byte_wide, word_wide, plain_right, plain_sub, int_mul, int_add, int_of, ygx_get_def, table_lengths,
    INT_LT, INT_POS, NUM_OF_INT, LET_THM, widen_byte, widen, wide_shift, word_less, ygx_result_11, UNWIND_THM1, UNWIND_THM2, engine_fields] >>
  Cases_on `d.range - l <= d.offset`
  >- (`~(d.offset < d.range - l)` by asm_rewrite_tac [NOT_LESS] >> asm_rewrite_tac [PAIR_EQ] >> strip_tac >>
      rpt (BasicProvers.VAR_EQ_TAC) >>
      `ygx_leading_zeros (n2w l : word32) = 31 - LOG2 l` by (match_mp_tac zeros_of >> asm_rewrite_tac []) >>
      qspec_then `l` mp_tac lps_shift >> asm_rewrite_tac [] >> strip_tac >>
      `23 <= 31 - LOG2 l /\ 31 - LOG2 l < 2 ** 63 /\ 31 - LOG2 l - 23 = 8 - LOG2 l /\ 8 - LOG2 l < 2 ** 63 /\ 8 - LOG2 l < 32 /\ c.valMPS <= 1` by
        (qpat_x_assum `256 <= _ * _` kall_tac >> qpat_x_assum `_ * _ < 512` kall_tac >> simp_tac std_ss [] >> decide_tac) >>
      asm_simp_tac bool_ss [sub_wraps, DB.fetch "YugoExport" "y_core_2eleading_5fzeros_07b7845f60b2_exec_runs_eq", free_sub, free_count,
        shift_32, int_sub, ygx_result_11, UNWIND_THM1, UNWIND_THM2] >>
      qexists_tac `y_cabac_2eEngine_mk (n2w l << (8 - LOG2 l)) (y_cabac_2eEngine_field_offset_5f e - ((w2w (w - n2w l : word32) : word64) << 32))
        (y_cabac_2eEngine_field_available_5f e)` >> conj_tac >- flip >> rewrite_tac [engine_fields] >>
      match_mp_tac engine_less >> asm_rewrite_tac [] >>
      `w2n (n2w l : word32) * 2 ** (8 - LOG2 l) < 512` by asm_rewrite_tac [] >> imp_res_tac scaled_range >> asm_rewrite_tac []) >>
  `d.offset < d.range - l` by (pop_assum mp_tac >> rewrite_tac [NOT_LESS_EQUAL]) >> asm_rewrite_tac [PAIR_EQ] >> strip_tac >>
  rpt (BasicProvers.VAR_EQ_TAC) >> Cases_on `d.range - l < 256` >>
  asm_simp_tac bool_ss [count_32, shift_32, ygx_result_11, UNWIND_THM1, UNWIND_THM2]
  >- (qexists_tac `y_cabac_2eEngine_mk ((w - n2w l) << 1) (y_cabac_2eEngine_field_offset_5f e) (y_cabac_2eEngine_field_available_5f e)` >>
      conj_tac >- flip >> rewrite_tac [engine_fields] >> match_mp_tac engine_ranged >>
      `w2n (w - n2w l) * 2 ** 1 < 512` by (asm_rewrite_tac [] >> simp_tac std_ss [] >> decide_tac) >>
      imp_res_tac scaled_range >> asm_rewrite_tac []) >>
  qexists_tac `y_cabac_2eEngine_mk ((w - n2w l) << 0) (y_cabac_2eEngine_field_offset_5f e) (y_cabac_2eEngine_field_available_5f e)` >>
  conj_tac >- flip >> rewrite_tac [engine_fields] >> match_mp_tac engine_ranged >>
  `w2n (w - n2w l) * 2 ** 0 < 512` by (asm_rewrite_tac [] >> simp_tac std_ss [] >> decide_tac) >>
  imp_res_tac scaled_range >> asm_rewrite_tac []
QED
val _ = export_theory();
