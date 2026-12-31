open HolKernel Parse boolLib bossLib arithmeticTheory listTheory pairTheory wordsTheory wordsLib integerTheory integer_wordTheory intLib;
open YugoTypesTheory YugoExportTheory YugoExecTheory YugoExecLibTheory;
open CabacSpecTheory CabacBypassSpecTheory CabacBinsSpecTheory CabacQuotientTheory CabacAlgTheory CabacStepTheory CabacStreamTheory CabacReferenceTheory CabacCacheTheory;
open CabacEngineRefillTheory CabacBypassTheory CabacReadTheory CabacStartTheory CabacIntervalTheory CabacShiftTheory CabacChooseTheory CabacDecisionTheory CabacCachedTheory CabacFlagsTheory CabacRunLib;
val _ = new_theory "CabacUnit";
val _ = intLib.deprecate_int ();
val flip = rpt gen_tac >> rewrite_tac [FST, SND] >> MATCH_ACCEPT_TAC EQ_SYM_EQ;
val outcomes = [ygx_result_11, FST, SND, UNWIND_THM1, UNWIND_THM2, TypeBase.case_def_of ``:y_Result_3c_28_29_2c_20i32_3e``,
  TypeBase.case_def_of ``:y_tuple_28i32_3b_29``, DB.fetch "YugoTypes" "y_tuple_28i32_3b_29_field_0_def",
  DB.fetch "YugoTypes" "y_tuple_28i32_3b_29_f0_def"];

Theorem one_more:
  !bits d n. one_bit bits (more_bits bits d n) = more_bits bits d (n + 1)
Proof
  rpt gen_tac >> `n + 1 = SUC n` by decide_tac >> pop_assum SUBST1_TAC >>
  simp [one_bit_def, more_bits_def, bits_value_def, EXP, LEFT_ADD_DISTRIB, DB.fetch "CabacSpec" "decoder_component_equality"]
QED
Theorem sign_value:
  ygx_mul T T (2w : word64) 0w = YgxOk 0w /\ ygx_mul T T (2w : word64) 1w = YgxOk 2w /\
  ygx_sub T T (1w : word64) 0w = YgxOk (i2w 1) /\ ygx_sub T T (1w : word64) 2w = YgxOk (i2w (~1)) /\ (i2w 0 : word64) = 0w /\
  ygx_value T (n2w 1 : word64) <> ygx_value T (0w : word64) /\ ygx_value F (1w : word32) <> ygx_value F (0w : word32)
Proof
  EVAL_TAC
QED
Theorem bypass_moves:
  !bits d. (SND (decode_bypass bits d)).position = d.position + 1
Proof
  rpt gen_tac >> rewrite_tac [bypass_value, SND] >> COND_CASES_TAC >> asm_simp_tac (srw_ss()) [one_bit_def]
QED
Theorem unit_cached:
  !data f p g k n. engine_has data f p g (k + (n + 1)) /\ n <= 7 /\ (g.offset + 1) * 2 ** n <= 512 /\ g.range < 512 /\ LENGTH data < 2 ** 60 ==>
    ?h h1. (!r. y_cabac_2eEngine_2econsume_5fcached_exec_runs f (n2w p) (n2w (n + 1)) r <=> r = (h, n2w (p + (n + 1)))) /\
           (!r. y_cabac_2eEngine_2ebypass_5fvalue_exec_runs h r <=>
                r = (if FST (decode_bypass (stream data) (more_bits (stream data) g n)) = 0 then 0w else 1w, h1)) /\
           engine_reads data h1 (p + (n + 1)) (SND (decode_bypass (stream data) (more_bits (stream data) g n)))
Proof
  rpt strip_tac >>
  `(g.offset + 1) * 2 ** (n + 1) <= 2 ** 31` by
    (`(g.offset + 1) * 2 ** (n + 1) = 2 * ((g.offset + 1) * 2 ** n)` by
       (rewrite_tac [GSYM ADD1, EXP] >> simp_tac bool_ss [AC MULT_ASSOC MULT_COMM]) >> asm_rewrite_tac [] >>
     match_mp_tac LESS_EQ_TRANS >> qexists_tac `2 * 512` >> asm_rewrite_tac [LE_MULT_LCANCEL] >> simp_tac std_ss []) >>
  qspecl_then [`data`, `f`, `p`, `g`, `k`, `n + 1`] mp_tac consume_wide >> asm_rewrite_tac [] >>
  disch_then (qx_choose_then `h` strip_assume_tac) >> drule has_reads >> strip_tac >>
  `(more_bits (stream data) g (n + 1)).range < 512` by asm_simp_tac (srw_ss()) [more_bits_def] >>
  qspecl_then [`data`, `h`, `p + (n + 1)`, `more_bits (stream data) g (n + 1)`] mp_tac value_runs >> asm_rewrite_tac [] >>
  disch_then (qx_choose_then `h1` strip_assume_tac) >> map_every qexists_tac [`h`, `h1`] >>
  asm_rewrite_tac [bypass_value, FST, SND, one_more] >>
  `(more_bits (stream data) g n).range = (more_bits (stream data) g (n + 1)).range` by simp [more_bits_def] >> asm_rewrite_tac [] >>
  gen_tac >> COND_CASES_TAC >> asm_rewrite_tac [DECIDE ``1 <> 0n``]
QED
Theorem unit_parts:
  !bits d c v d2 c1. decode_unit bits d c = (v, d2, c1) ==>
    ?bin d1. decode_decision bits d c = (bin, d1, c1) /\
      (if bin <> 0 then v = 0i /\ d2 = d1
       else v = (if FST (decode_bypass bits d1) = 0 then 1i else ~1i) /\ d2 = SND (decode_bypass bits d1))
Proof
  rpt gen_tac >> `?b f k. decode_decision bits d c = (b, f, k)` by metis_tac [PAIR] >>
  `?s g. decode_bypass bits f = (s, g)` by metis_tac [PAIR] >>
  asm_simp_tac (srw_ss()) [decode_unit_def, LET_THM] >> COND_CASES_TAC >> asm_rewrite_tac [] >> strip_tac >> full_simp_tac (srw_ss()) []
QED
val unit_rule = DB.fetch "YugoExport" "y_cabac_2eEngine_2esigned_5funit_exec_runs_eq";
val unit_steps = [decision_fields, sign_value, int_add, enough] @ outcomes;
Theorem unit_zero:
  !data e f p g k n d1 c c1 v d2.
    (!r. y_cabac_2eEngine_2einterval_exec_runs e (context_byte c) r <=> r = (y_cabac_2eDecision_mk (n2w 0) (n2w n), f, context_byte c1)) /\
    engine_reads data f p g /\ y_cabac_2eEngine_field_available_5f f = n2w k /\ k <= 32 /\ n <= 7 /\ (g.offset + 1) * 2 ** n <= 512 /\
    g.range < 512 /\ LENGTH data < 2 ** 60 /\ more_bits (stream data) g n = d1 /\ valid_decoder d1 /\ d1.position = p + n /\
    (if p + n <= 8 * LENGTH data then
       ?e'. (!r. y_cabac_2eEngine_2eshift_exec_runs f data (n2w p) (n2w n) r <=>
                 r = (y_Result_3c_28_29_2c_20i32_3e_c0 y_tuple_28_29_mk, e', n2w (p + n))) /\ engine_reads data e' (p + n) d1
     else !r. y_cabac_2eEngine_2eshift_exec_runs f data (n2w p) (n2w n) r <=> r = (y_Result_3c_28_29_2c_20i32_3e_c1 0xFFFFFFEAw, f, n2w p)) /\
    v = (if FST (decode_bypass (stream data) d1) = 0 then 1i else ~1i) /\ d2 = SND (decode_bypass (stream data) d1) ==>
    if d2.position <= 8 * LENGTH data then
      ?e'. (!r. y_cabac_2eEngine_2esigned_5funit_exec_runs e data (n2w p) (context_byte c) r <=>
                r = (y_Result_3ci64_2c_20i32_3e_c0 (i2w v), e', n2w d2.position, context_byte c1)) /\
           engine_reads data e' d2.position d2 /\ valid_decoder d2
    else ?e' q. !r. y_cabac_2eEngine_2esigned_5funit_exec_runs e data (n2w p) (context_byte c) r <=>
                    r = (y_Result_3ci64_2c_20i32_3e_c1 0xFFFFFFEAw, e', q, context_byte c1)
Proof
  rpt strip_tac >> drule bypass_valid >> disch_then (qspec_then `stream data` assume_tac) >>
  `d2.position = p + (n + 1)` by
    (qpat_x_assum `d2 = _` SUBST1_TAC >> asm_rewrite_tac [bypass_moves, ADD_ASSOC]) >>
  `n + 1 < 2 ** 63 /\ k < 2 ** 63` by
    (qpat_x_assum `n <= 7` mp_tac >> qpat_x_assum `k <= 32` mp_tac >> rpt (pop_assum kall_tac) >> simp_tac std_ss [] >> decide_tac) >>
  qpat_x_assum `v = _` SUBST_ALL_TAC >> qpat_x_assum `d2 = _` (assume_tac o GSYM) >>
  Cases_on `n + 1 <= k`
  >- (`engine_has data f p g k` by (match_mp_tac has_count >> asm_rewrite_tac []) >> drule has_reads >> strip_tac >>
      `k = k - (n + 1) + (n + 1) /\ p + (n + 1) <= 8 * LENGTH data` by
        (qpat_x_assum `n + 1 <= k` mp_tac >> qpat_x_assum `p + k <= _` mp_tac >> rpt (pop_assum kall_tac) >> decide_tac) >>
      `engine_has data f p g (k - (n + 1) + (n + 1))` by metis_tac [] >>
      qspecl_then [`data`, `f`, `p`, `g`, `k - (n + 1)`, `n`] mp_tac unit_cached >> asm_rewrite_tac [] >> strip_tac >>
      qexists_tac `h1` >> asm_rewrite_tac [] >> Cases_on `FST (decode_bypass (stream data) d1) = 0` >>
      full_simp_tac bool_ss [] >> qpat_x_assum `k = _` kall_tac >> run_tac unit_rule unit_steps) >>
  `k < n + 1 /\ n + 1 <= 25` by (qpat_x_assum `~(n + 1 <= k)` mp_tac >> qpat_x_assum `n <= 7` mp_tac >> rpt (pop_assum kall_tac) >> decide_tac) >>
  `engine_has data f p g k` by (match_mp_tac has_count >> asm_rewrite_tac []) >>
  qspecl_then [`data`, `f`, `p`, `g`, `k`, `n + 1`] mp_tac refill_short >> asm_rewrite_tac [] >>
  Cases_on `p + (n + 1) <= 8 * LENGTH data` >> asm_rewrite_tac [] >> strip_tac
  >- (qspecl_then [`data`, `f'`, `p`, `g`, `j`, `n`] mp_tac unit_cached >> asm_rewrite_tac [] >> strip_tac >>
      qexists_tac `h1` >> asm_rewrite_tac [] >> Cases_on `FST (decode_bypass (stream data) d1) = 0` >>
      full_simp_tac bool_ss [] >> run_tac unit_rule unit_steps) >>
  qpat_x_assum `if _ then _ else _` mp_tac >> COND_CASES_TAC >> asm_rewrite_tac [] >> strip_tac
  >- (map_every qexists_tac [`e'`, `n2w (p + n)`] >> run_tac unit_rule unit_steps) >>
  map_every qexists_tac [`f`, `n2w p`] >> run_tac unit_rule unit_steps
QED
Theorem signed_unit_decodes:
  !data e p d c v d2 c1.
    engine_reads data e p d /\ valid_decoder d /\ valid_context c /\ LENGTH data < 2 ** 60 /\
    decode_unit (stream data) d c = (v, d2, c1) ==>
    if d2.position <= 8 * LENGTH data then
      ?e'. (!r. y_cabac_2eEngine_2esigned_5funit_exec_runs e data (n2w p) (context_byte c) r <=>
                r = (y_Result_3ci64_2c_20i32_3e_c0 (i2w v), e', n2w d2.position, context_byte c1)) /\
           engine_reads data e' d2.position d2 /\ valid_decoder d2 /\ valid_context c1
    else ?e' q. !r. y_cabac_2eEngine_2esigned_5funit_exec_runs e data (n2w p) (context_byte c) r <=>
                    r = (y_Result_3ci64_2c_20i32_3e_c1 0xFFFFFFEAw, e', q, context_byte c1)
Proof
  rpt strip_tac >> drule unit_parts >> strip_tac >> drule_all split_parts >> strip_tac >> drule_all decision_valid >> strip_tac >>
  imp_res_tac engine_position >> qpat_x_assum `d.position = p` (SUBST_ALL_TAC o GSYM) >>
  `?k. engine_has data e d.position d k` by metis_tac [engine_reads_def] >> drule has_reads >> strip_tac >>
  qspecl_then [`data`, `e`, `d.position`, `d`, `c`, `bin`, `x`, `off`, `n`, `c1`] mp_tac interval_runs >>
  `c.pStateIdx < 64 /\ c.valMPS < 2` by full_simp_tac bool_ss [valid_context_def] >> asm_rewrite_tac [] >>
  disch_then (qx_choose_then `f` strip_assume_tac) >>
  `(off + 1) * 2 ** n <= 512` by metis_tac [scaled_room] >>
  qabbrev_tac `g = <| range := x * 2 ** n; offset := off; position := d.position |>` >>
  `g.offset = off /\ g.range = x * 2 ** n /\ g.position = d.position` by simp [Abbr `g`] >>
  `more_bits (stream data) g n = d1` by (qunabbrev_tac `g` >> asm_rewrite_tac [more_moved]) >>
  `d1.position = d.position + n` by asm_simp_tac (srw_ss()) [moved_def] >>
  qpat_x_assum `d1 = _` kall_tac >>
  qspecl_then [`data`, `f`, `d.position`, `g`, `n`] mp_tac shift_many >> asm_rewrite_tac [] >> strip_tac >>
  qpat_x_assum `if bin <> 0 then _ else _` mp_tac >> Cases_on `bin = 0` >> asm_rewrite_tac [] >> strip_tac
  >- (qpat_x_assum `bin = 0` SUBST_ALL_TAC >>
      qspecl_then [`data`, `e`, `f`, `d.position`, `g`, `k`, `n`, `d1`, `c`, `c1`, `v`, `d2`] mp_tac unit_zero >> asm_rewrite_tac []) >>
  `bin = 1` by (qpat_x_assum `bin < 2` mp_tac >> qpat_x_assum `bin <> 0` mp_tac >> rpt (pop_assum kall_tac) >> decide_tac) >>
  qpat_x_assum `bin = 1` SUBST_ALL_TAC >> qpat_x_assum `if _ then _ else _` mp_tac >> COND_CASES_TAC >> asm_rewrite_tac [] >> strip_tac
  >- (qexists_tac `e'` >> asm_rewrite_tac [sign_value] >> run_tac unit_rule unit_steps) >>
  map_every qexists_tac [`f`, `n2w d.position`] >> run_tac unit_rule unit_steps
QED
val _ = export_theory();
