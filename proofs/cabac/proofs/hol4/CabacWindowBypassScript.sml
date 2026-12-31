open HolKernel Parse boolLib bossLib arithmeticTheory pairTheory wordsTheory wordsLib integerTheory integer_wordTheory intLib;
open YugoTypesTheory YugoExportTheory YugoExecTheory YugoExecLibTheory;
open CabacSpecTheory CabacBypassSpecTheory CabacAlgTheory CabacReferenceTheory CabacEngineRefillTheory CabacBypassTheory;
val _ = new_theory "CabacWindowBypass";
val _ = intLib.deprecate_int ();

Definition window_reads_def:
  window_reads bits w d u <=>
    w2n (y_avc_5fcabac_5fscan_2eResidualWindow_field_range w) = d.range /\
    y_avc_5fcabac_5fscan_2eResidualWindow_field_used w = n2w u /\
    window bits d.range (w2n (y_avc_5fcabac_5fscan_2eResidualWindow_field_gap w)) u d.offset d.position
End
Theorem window_fields:
  (!a b c d. y_avc_5fcabac_5fscan_2eResidualWindow_field_active (y_avc_5fcabac_5fscan_2eResidualWindow_mk a b c d) = a) /\
  (!a b c d. y_avc_5fcabac_5fscan_2eResidualWindow_field_range (y_avc_5fcabac_5fscan_2eResidualWindow_mk a b c d) = b) /\
  (!a b c d. y_avc_5fcabac_5fscan_2eResidualWindow_field_gap (y_avc_5fcabac_5fscan_2eResidualWindow_mk a b c d) = c) /\
  (!a b c d. y_avc_5fcabac_5fscan_2eResidualWindow_field_used (y_avc_5fcabac_5fscan_2eResidualWindow_mk a b c d) = d)
Proof
  rpt conj_tac >> rpt gen_tac >> EVAL_TAC
QED
Theorem window_bypass:
  !bits d g u. window bits d.range g u d.offset d.position /\ u + 1 <= 55 ==>
    (2 * g < d.range * 2 ** 55 <=> d.range <= (one_bit bits d).offset) /\
    window bits d.range (if 2 * g < d.range * 2 ** 55 then 2 * g else 2 * g - d.range * 2 ** 55) (u + 1)
      (SND (decode_bypass bits d)).offset (d.position + 1)
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`bits`, `d.range`, `g`, `u`, `d.offset`, `d.position`, `1`] mp_tac window_shift >> asm_rewrite_tac [] >>
  `d.range * 2 ** 1 = 2 * d.range /\ g * 2 ** 1 = 2 * g /\
   d.offset * 2 ** 1 + bits_value bits d.position 1 = (one_bit bits d).offset` by
    (rewrite_tac [one_bit_fields, bits_value_def, DECIDE ``1 = SUC 0``, EXP] >> simp_tac arith_ss []) >>
  asm_rewrite_tac [] >> strip_tac >>
  qspecl_then [`bits`, `2 * d.range`, `2 * g`, `u + 1`, `(one_bit bits d).offset`, `d.position + 1`, `d.range`] mp_tac window_compare >>
  qspecl_then [`bits`, `2 * d.range`, `2 * g`, `u + 1`, `(one_bit bits d).offset`, `d.position + 1`, `d.range`] mp_tac window_lps >>
  qspecl_then [`bits`, `2 * d.range`, `2 * g`, `u + 1`, `(one_bit bits d).offset`, `d.position + 1`, `d.range`] mp_tac window_mps >>
  asm_rewrite_tac [DECIDE ``d <= 2 * d /\ 2 * d - d = d:num``, GSYM NOT_LESS] >> rpt strip_tac >> asm_rewrite_tac [] >>
  rewrite_tac [bypass_value, SND] >> Cases_on `d.range <= (one_bit bits d).offset` >>
  (`~((one_bit bits d).offset < d.range)` by asm_rewrite_tac [NOT_LESS] ORELSE
   `(one_bit bits d).offset < d.range` by (pop_assum mp_tac >> rewrite_tac [NOT_LESS_EQUAL])) >>
  full_simp_tac bool_ss [DB.fetch "CabacSpec" "decoder_accfupds", combinTheory.K_THM]
QED
Theorem below_top:
  !a r. r < 512 /\ a < r * 2 ** 54 ==> a < 2 ** 63
Proof
  simp_tac std_ss [] >> rpt strip_tac >> decide_tac
QED
Theorem halved:
  !a r. (a < r * 2 ** 54 <=> 2 * a < r * 2 ** 55) /\ 2 * (a - r * 2 ** 54) = 2 * a - r * 2 ** 55 /\
    (a < r * 2 ** 55 ==> ~(a < r * 2 ** 54) ==> r * 2 ** 54 <= a /\ a - r * 2 ** 54 < r * 2 ** 54)
Proof
  simp_tac std_ss [] >> rpt gen_tac >> decide_tac
QED
Theorem half_word:
  !w:word32. w2n w < 512 ==> w2n ((w2w w : word64) << 54) = w2n w * 2 ** 54
Proof
  rpt strip_tac >> `(w2w w : word64) << 54 = n2w (2 ** 54 * w2n w)` by rewrite_tac [GSYM word_mul_n2w, w2w_def, WORD_MUL_LSL] >>
  pop_assum SUBST1_TAC >> `18014398509481984 * w2n w < 18446744073709551616` by decide_tac >>
  full_simp_tac std_ss [w2n_n2w, dimword_64] >> decide_tac
QED
Theorem shifts:
  !a:word64. ygx_shift F F F a (54w : word64) = YgxOk (a << 54) /\ ygx_shift F F F a (1w : word64) = YgxOk (a << 1)
Proof
  gen_tac >> conj_tac >> match_mp_tac shift_left >> simp_tac std_ss []
QED
val flip = rpt gen_tac >> rewrite_tac [FST, SND] >> MATCH_ACCEPT_TAC EQ_SYM_EQ;
Theorem window_bypass_decodes:
  !bits w d u. window_reads bits w d u /\ d.offset < d.range /\ d.range < 512 /\ u + 1 <= 55 ==>
    ?w'. (!r. y_avc_5fcabac_5fscan_2eResidualWindow_2ebypass_5fbit_exec_runs w r <=> r = (n2w (FST (decode_bypass bits d)), w')) /\
         window_reads bits w' (SND (decode_bypass bits d)) (u + 1)
Proof
  rewrite_tac [window_reads_def] >> rpt strip_tac >>
  qabbrev_tac `g = y_avc_5fcabac_5fscan_2eResidualWindow_field_gap w` >>
  qabbrev_tac `n = y_avc_5fcabac_5fscan_2eResidualWindow_field_range w` >>
  qspecl_then [`bits`, `d`, `w2n g`, `u`] mp_tac window_bypass >> asm_rewrite_tac [] >> strip_tac >>
  `(SND (decode_bypass bits d)).range = d.range /\ (SND (decode_bypass bits d)).position = d.position + 1` by
    (rewrite_tac [bypass_value, SND] >> COND_CASES_TAC >> simp [one_bit_fields]) >>
  `u < 2 ** 63 /\ 1n < 2 ** 63` by (simp_tac std_ss [] >> decide_tac) >>
  `w2n ((w2w n : word64) << 54) = d.range * 2 ** 54` by (`w2n n < 512` by asm_rewrite_tac [] >> imp_res_tac half_word >> asm_rewrite_tac []) >>
  `w2n g < d.range * 2 ** 55` by (qpat_x_assum `window _ _ (w2n g) _ _ _` mp_tac >> rewrite_tac [window_def] >> strip_tac) >>
  asm_simp_tac bool_ss [DB.fetch "YugoExport" "y_avc_5fcabac_5fscan_2eResidualWindow_2ebypass_5fbit_exec_runs_eq", widen, shifts,
    word_less, sub_wraps, free_add, window_fields, ygx_result_11, UNWIND_THM1, UNWIND_THM2] >>
  `decode_bypass bits d = (if d.range <= (one_bit bits d).offset then 1 else 0, SND (decode_bypass bits d))` by
    rewrite_tac [bypass_value, SND] >>
  pop_assum (fn th => CONV_TAC (STRIP_QUANT_CONV (LAND_CONV (ONCE_REWRITE_CONV [th])))) >> rewrite_tac [FST] >>
  Cases_on `w2n g < d.range * 2 ** 54`
  >- (`2 * w2n g < d.range * 2 ** 55` by metis_tac [halved] >> `d.range <= (one_bit bits d).offset` by metis_tac [] >>
      `w2n g < 2 ** 63` by (match_mp_tac below_top >> qexists_tac `d.range` >> asm_rewrite_tac []) >> imp_res_tac doubled >>
      qexists_tac `y_avc_5fcabac_5fscan_2eResidualWindow_mk (y_avc_5fcabac_5fscan_2eResidualWindow_field_active w) n (g << 1) (n2w (u + 1))` >>
      asm_rewrite_tac [window_fields] >> full_simp_tac bool_ss [] >> flip) >>
  `~(2 * w2n g < d.range * 2 ** 55)` by metis_tac [halved] >> `~(d.range <= (one_bit bits d).offset)` by metis_tac [] >>
  `d.range * 2 ** 54 <= w2n g /\ w2n g - d.range * 2 ** 54 < d.range * 2 ** 54` by metis_tac [halved] >>
  `w2n (g - w2w n << 54) = w2n g - d.range * 2 ** 54` by
    (`w2n ((w2w n : word64) << 54) <= w2n g` by asm_rewrite_tac [] >> imp_res_tac sub_value >> asm_rewrite_tac []) >>
  `w2n (g - w2w n << 54) < 2 ** 63` by (match_mp_tac below_top >> qexists_tac `d.range` >> asm_rewrite_tac []) >> imp_res_tac doubled >>
  qexists_tac `y_avc_5fcabac_5fscan_2eResidualWindow_mk (y_avc_5fcabac_5fscan_2eResidualWindow_field_active w) n ((g - w2w n << 54) << 1) (n2w (u + 1))` >>
  asm_rewrite_tac [window_fields, halved] >> full_simp_tac bool_ss [] >> flip
QED
val _ = export_theory();
