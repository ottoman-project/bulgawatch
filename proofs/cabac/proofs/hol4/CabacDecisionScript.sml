open HolKernel Parse boolLib bossLib arithmeticTheory listTheory pairTheory wordsTheory wordsLib integerTheory integer_wordTheory intLib;
open YugoTypesTheory YugoExportTheory YugoExecTheory YugoExecLibTheory;
open CabacSpecTheory CabacBypassSpecTheory CabacAlgTheory CabacStepTheory CabacStreamTheory CabacCacheTheory;
open CabacEngineRefillTheory CabacBypassTheory CabacStartTheory CabacIntervalTheory CabacShiftTheory CabacChooseTheory;
val _ = new_theory "CabacDecision";
val _ = intLib.deprecate_int ();
val flip = rpt gen_tac >> rewrite_tac [FST, SND] >> MATCH_ACCEPT_TAC EQ_SYM_EQ;

Theorem decision_fields:
  (!a b. y_cabac_2eDecision_field_bin (y_cabac_2eDecision_mk a b) = a) /\ (!a b. y_cabac_2eDecision_field_bits (y_cabac_2eDecision_mk a b) = b)
Proof
  rpt strip_tac >> EVAL_TAC
QED
Theorem more_moved:
  !bits x off p n. more_bits bits <| range := x * 2 ** n; offset := off; position := p |> n = moved bits x off p n
Proof
  simp [more_bits_def, moved_def]
QED
Theorem scaled_room:
  !off x n. off < x /\ x * 2 ** n < 512 ==> (off + 1) * 2 ** n <= 512 /\ off * 2 ** n + 2 ** n <= x * 2 ** n
Proof
  rpt gen_tac >> strip_tac >> `(off + 1) * 2 ** n <= x * 2 ** n` by (rewrite_tac [LE_MULT_RCANCEL] >> decide_tac) >>
  pop_assum mp_tac >> rewrite_tac [RIGHT_ADD_DISTRIB, MULT_CLAUSES] >> decide_tac
QED
Theorem moved_valid:
  !bits x off p n. off < x /\ 256 <= x * 2 ** n /\ x * 2 ** n < 512 ==> valid_decoder (moved bits x off p n)
Proof
  rpt strip_tac >> imp_res_tac scaled_room >> assume_tac (Q.SPECL [`n`, `bits`, `p`] bits_value_bound) >>
  asm_simp_tac (srw_ss()) [valid_decoder_def, moved_def] >> decide_tac
QED
Theorem next_context:
  !c. c.pStateIdx < 64 /\ c.valMPS < 2 ==>
    (after_mps c).pStateIdx < 64 /\ (after_mps c).valMPS < 2 /\ (after_lps c).pStateIdx < 64 /\ (after_lps c).valMPS < 2
Proof
  gen_tac >> strip_tac >> `LENGTH trans_idx_lps = 64 /\ EVERY (\x. x < 64) trans_idx_lps` by EVAL_TAC >>
  `EL c.pStateIdx trans_idx_lps < 64` by full_simp_tac std_ss [EVERY_EL] >>
  asm_simp_tac (srw_ss()) [after_mps_def, after_lps_def, trans_idx_mps_def] >> rpt conj_tac >> rpt COND_CASES_TAC >> decide_tac
QED
Theorem decision_decodes:
  !data e p d c bin d1 c1.
    engine_reads data e p d /\ valid_decoder d /\ c.pStateIdx < 64 /\ c.valMPS < 2 /\ LENGTH data < 2 ** 60 /\
    decode_decision (stream data) d c = (bin, d1, c1) ==>
    if d1.position <= 8 * LENGTH data then
      ?e'. (!r. y_cabac_2eEngine_2edecision_exec_runs e data (n2w p) (context_byte c) r <=>
                r = (y_Result_3ci64_2c_20i32_3e_c0 (n2w bin), e', n2w d1.position, context_byte c1)) /\
           engine_reads data e' d1.position d1 /\ valid_decoder d1 /\ c1.pStateIdx < 64 /\ c1.valMPS < 2
    else ?e'. !r. y_cabac_2eEngine_2edecision_exec_runs e data (n2w p) (context_byte c) r <=>
                  r = (y_Result_3ci64_2c_20i32_3e_c1 0xFFFFFFEAw, e', n2w p, context_byte c1)
Proof
  rpt strip_tac >> `?b x off n k. split d c = (b, x, off, n, k)` by metis_tac [PAIR] >>
  `256 <= d.range /\ d.range < 512 /\ d.offset < d.range` by full_simp_tac bool_ss [valid_decoder_def] >>
  imp_res_tac engine_position >> qpat_x_assum `d.position = p` (SUBST_ALL_TAC o GSYM) >>
  qspecl_then [`stream data`, `d`, `c`, `b`, `x`, `off`, `n`, `k`] mp_tac split_decides >> asm_rewrite_tac [PAIR_EQ] >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  `c1.pStateIdx < 64 /\ c1.valMPS < 2` by
    (`c1 = after_mps c \/ c1 = after_lps c` by
       (qpat_x_assum `split _ _ = _` mp_tac >> rewrite_tac [split_def, LET_THM] >> BETA_TAC >> COND_CASES_TAC >> rewrite_tac [PAIR_EQ] >>
        rpt strip_tac >> asm_rewrite_tac []) >> pop_assum SUBST1_TAC >> imp_res_tac next_context >> asm_rewrite_tac []) >>
  qspecl_then [`data`, `e`, `d.position`, `d`, `c`, `b`, `x`, `off`, `n`, `c1`] mp_tac interval_runs >> asm_rewrite_tac [] >>
  disch_then (qx_choose_then `f` strip_assume_tac) >>
  `(off + 1) * 2 ** n <= 512` by metis_tac [scaled_room] >>
  `valid_decoder (moved (stream data) x off d.position n)` by (match_mp_tac moved_valid >> asm_rewrite_tac []) >>
  qspecl_then [`data`, `f`, `d.position`, `<| range := x * 2 ** n; offset := off; position := d.position |>`, `n`] mp_tac shift_many >>
  `(<| range := x * 2 ** n; offset := off; position := d.position |> : decoder).offset = off` by simp [] >>
  `(moved (stream data) x off d.position n).position = d.position + n` by simp [moved_def] >>
  `ygx_value F (1w : word32) <> ygx_value F (0w : word32)` by EVAL_TAC >>
  asm_rewrite_tac [more_moved] >> Cases_on `d.position + n <= 8 * LENGTH data` >> asm_rewrite_tac [] >> strip_tac
  >- (qexists_tac `e'` >>
      asm_simp_tac bool_ss [DB.fetch "YugoExport" "y_cabac_2eEngine_2edecision_exec_runs_eq", decision_fields, ygx_result_11, FST, SND,
        UNWIND_THM1, UNWIND_THM2, TypeBase.case_def_of ``:y_Result_3c_28_29_2c_20i32_3e``] >> flip) >>
  qexists_tac `f` >>
  asm_simp_tac bool_ss [DB.fetch "YugoExport" "y_cabac_2eEngine_2edecision_exec_runs_eq", decision_fields, ygx_result_11, FST, SND,
    UNWIND_THM1, UNWIND_THM2, TypeBase.case_def_of ``:y_Result_3c_28_29_2c_20i32_3e``, DB.fetch "YugoTypes" "y_tuple_28i32_3b_29_field_0_def",
    DB.fetch "YugoTypes" "y_tuple_28i32_3b_29_f0_def", TypeBase.case_def_of ``:y_tuple_28i32_3b_29``] >> flip
QED
Theorem bypass_valid:
  !bits d. valid_decoder d ==> valid_decoder (SND (decode_bypass bits d))
Proof
  rewrite_tac [valid_decoder_def] >> rpt gen_tac >> strip_tac >> imp_res_tac bypass_keeps >>
  rpt (first_x_assum (qspec_then `bits` assume_tac)) >> asm_rewrite_tac []
QED
Theorem terminate_valid:
  !bits d d1. valid_decoder d /\ decode_terminate bits d = (0, d1) ==> valid_decoder d1
Proof
  rpt gen_tac >> strip_tac >> qpat_x_assum `valid_decoder d` (strip_assume_tac o REWRITE_RULE [valid_decoder_def]) >>
  qpat_x_assum `decode_terminate _ _ = _` mp_tac >> rewrite_tac [decode_terminate_def, LET_THM] >> BETA_TAC >>
  Cases_on `d.range - 2 <= d.offset` >> asm_rewrite_tac [PAIR_EQ, DECIDE ``1 <> 0n``] >> disch_then (SUBST1_TAC o SYM) >>
  Cases_on `d.range - 2 < 256`
  >- (`256 <= (d.range - 2) * 2 ** 1 /\ (d.range - 2) * 2 ** 1 < 512 /\ d.offset < d.range - 2` by (simp_tac std_ss [] >> decide_tac) >>
      `renorm bits <| range := d.range - 2; offset := d.offset; position := d.position |> = moved bits (d.range - 2) d.offset d.position 1` by
        (match_mp_tac renorm_moved >> asm_rewrite_tac []) >>
      pop_assum SUBST1_TAC >> match_mp_tac moved_valid >> asm_rewrite_tac []) >>
  `256 <= (d.range - 2) * 2 ** 0 /\ (d.range - 2) * 2 ** 0 < 512 /\ d.offset < d.range - 2` by (simp_tac std_ss [] >> decide_tac) >>
  `renorm bits <| range := d.range - 2; offset := d.offset; position := d.position |> = moved bits (d.range - 2) d.offset d.position 0` by
    (match_mp_tac renorm_moved >> asm_rewrite_tac []) >>
  pop_assum SUBST1_TAC >> match_mp_tac moved_valid >> asm_rewrite_tac []
QED
val _ = export_theory();
