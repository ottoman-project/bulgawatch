open HolKernel Parse boolLib bossLib arithmeticTheory listTheory pairTheory wordsTheory wordsLib integerTheory integer_wordTheory intLib;
open YugoTypesTheory YugoExportTheory YugoExecTheory YugoExecLibTheory;
open CabacSpecTheory CabacBypassSpecTheory CabacBinsSpecTheory CabacAlgTheory CabacStepTheory CabacStreamTheory CabacCacheTheory;
open CabacEngineRefillTheory CabacBypassTheory CabacReadTheory CabacStartTheory CabacShiftTheory CabacCachedTheory CabacRunLib;
val _ = new_theory "CabacFlags";
val _ = intLib.deprecate_int ();
val flip = rpt gen_tac >> rewrite_tac [FST, SND] >> MATCH_ACCEPT_TAC EQ_SYM_EQ;
val outcomes = [ygx_result_11, FST, SND, UNWIND_THM1, UNWIND_THM2, TypeBase.case_def_of ``:y_Result_3ci64_2c_20i32_3e``,
  TypeBase.case_def_of ``:y_tuple_28i64_3b_29``, TypeBase.case_def_of ``:y_tuple_28i32_3b_29``,
  DB.fetch "YugoTypes" "y_tuple_28i32_3b_29_field_0_def", DB.fetch "YugoTypes" "y_tuple_28i32_3b_29_f0_def",
  DB.fetch "YugoTypes" "y_tuple_28i64_3b_29_field_0_def", DB.fetch "YugoTypes" "y_tuple_28i64_3b_29_f0_def"];

Theorem two_values:
  !b. b < 2 ==> b = 0 \/ b = 1
Proof
  decide_tac
QED
Theorem three_value:
  (!a. a < 2 ==> ygx_mul T T (4w : word64) (n2w a) = YgxOk (n2w (4 * a))) /\ (!b. b < 2 ==> ygx_mul T T (2w : word64) (n2w b) = YgxOk (n2w (2 * b))) /\
  (!a b. a < 2 /\ b < 2 ==> ygx_add T T (n2w (4 * a) : word64) (n2w (2 * b)) = YgxOk (n2w (4 * a + 2 * b))) /\
  (!a b c. a < 2 /\ b < 2 /\ c < 2 ==> ygx_add T T (n2w (4 * a + 2 * b) : word64) (n2w c) = YgxOk (n2w (4 * a + 2 * b + c))) /\
  (!a b c. a < 2 /\ b < 2 /\ c < 2 ==>
     (ygx_cast T F T (n2w (4 * a + 2 * b + c) : word64) : word32 ygx_result) = YgxOk (n2w (4 * a + 2 * b + c)))
Proof
  rpt conj_tac >> rpt gen_tac >> strip_tac >> imp_res_tac two_values >> rpt BasicProvers.VAR_EQ_TAC >> EVAL_TAC
QED
Theorem pair_value:
  (!b. b < 2 ==> ygx_add T T (1w : word64) (n2w b) = YgxOk (n2w (1 + b))) /\
  ygx_value T (n2w 1 : word64) <> ygx_value T (0w : word64) /\ ygx_value F (1w : word32) <> ygx_value F (0w : word32)
Proof
  rpt conj_tac >> rpt gen_tac >> rpt strip_tac >> imp_res_tac two_values >> rpt BasicProvers.VAR_EQ_TAC >> pop_assum mp_tac >> EVAL_TAC
QED
Theorem enough:
  !a b. a < 2 ** 63 /\ b < 2 ** 63 ==> (ygx_value T (n2w a : word64) >= ygx_value T (n2w b : word64) <=> b <= a)
Proof
  rpt strip_tac >> asm_simp_tac bool_ss [int_of, int_ge, INT_LE]
QED
Theorem three_parts:
  !bits d cs i j k v d3 cs3. decode_three bits d cs i j k = (v, d3, cs3) ==>
    ?a d1 cs1 b d2 cs2 c. decode_with bits d cs i = (a, d1, cs1) /\ decode_with bits d1 cs1 j = (b, d2, cs2) /\
      decode_with bits d2 cs2 k = (c, d3, cs3) /\ v = 4 * a + 2 * b + c
Proof
  rpt gen_tac >> `?a d1 cs1. decode_with bits d cs i = (a, d1, cs1)` by metis_tac [PAIR] >>
  `?b d2 cs2. decode_with bits d1 cs1 j = (b, d2, cs2)` by metis_tac [PAIR] >>
  `?c d4 cs4. decode_with bits d2 cs2 k = (c, d4, cs4)` by metis_tac [PAIR] >>
  asm_simp_tac (srw_ss()) [decode_three_def, LET_THM]
QED
Theorem three_cached:
  !data g p d cs i j k m v d3 cs3.
    engine_has data g p d (m + 21) /\ valid_decoder d /\ EVERY valid_context cs /\ i < LENGTH cs /\ j < LENGTH cs /\ k < LENGTH cs /\
    LENGTH data < 2 ** 60 /\ decode_three (stream data) d cs i j k = (v, d3, cs3) ==>
    ?a b c x y z g1 g2 g3 q1 q2 cs1 cs2.
      (!r. y_cabac_2eEngine_2ecached_5fdecision_exec_runs g (n2w p) (context_byte (EL i cs)) r <=> r = (n2w a, g1, q1, context_byte x)) /\
      (!r. y_cabac_2eEngine_2ecached_5fdecision_exec_runs g1 q1 (context_byte (EL j cs1)) r <=> r = (n2w b, g2, q2, context_byte y)) /\
      (!r. y_cabac_2eEngine_2ecached_5fdecision_exec_runs g2 q2 (context_byte (EL k cs2)) r <=>
           r = (n2w c, g3, n2w d3.position, context_byte z)) /\
      LUPDATE x i cs = cs1 /\ LUPDATE y j cs1 = cs2 /\ LUPDATE z k cs2 = cs3 /\ LENGTH cs1 = LENGTH cs /\ LENGTH cs2 = LENGTH cs /\
      a < 2 /\ b < 2 /\ c < 2 /\ v = 4 * a + 2 * b + c /\ d3.position <= 8 * LENGTH data /\ engine_reads data g3 d3.position d3 /\
      valid_decoder d3 /\ EVERY valid_context cs3
Proof
  rpt strip_tac >> drule three_parts >> strip_tac >> `m + 21 = m + 14 + 7` by decide_tac >> pop_assum SUBST_ALL_TAC >>
  qspecl_then [`data`, `g`, `p`, `d`, `cs`, `i`, `m + 14`, `a`, `d1`, `cs1`] mp_tac cached_with >> asm_rewrite_tac [] >>
  disch_then (qx_choosel_then [`g1`, `j1`, `x`] strip_assume_tac) >>
  `m + 14 + j1 = m + j1 + 7 + 7` by decide_tac >> pop_assum SUBST_ALL_TAC >>
  qspecl_then [`data`, `g1`, `d1.position`, `d1`, `cs1`, `j`, `m + j1 + 7`, `b`, `d2`, `cs2`] mp_tac cached_with >> asm_rewrite_tac [] >>
  disch_then (qx_choosel_then [`g2`, `j2`, `y`] strip_assume_tac) >>
  `m + j1 + 7 + j2 = m + j1 + j2 + 7` by decide_tac >> pop_assum SUBST_ALL_TAC >>
  qspecl_then [`data`, `g2`, `d2.position`, `d2`, `cs2`, `k`, `m + j1 + j2`, `c`, `d3`, `cs3`] mp_tac cached_with >> asm_rewrite_tac [] >>
  disch_then (qx_choosel_then [`g3`, `j3`, `z`] strip_assume_tac) >>
  map_every qexists_tac [`a`, `b`, `c`, `x`, `y`, `z`, `g1`, `g2`, `g3`, `n2w d1.position`, `n2w d2.position`, `cs1`, `cs2`] >>
  imp_res_tac has_reads >> asm_rewrite_tac [] >> qpat_x_assum `d3.position + _ <= _` mp_tac >> rpt (pop_assum kall_tac) >> decide_tac
QED
val three_rule = DB.fetch "YugoExport" "y_cabac_2eEngine_2ethree_5fflags_exec_runs_eq";
val with_arrays = [full_span, array_steps, three_value] @ outcomes;
Theorem three_flags_decode:
  !data e p d cs i j k v d3 cs3.
    engine_reads data e p d /\ valid_decoder d /\ EVERY valid_context cs /\ i < LENGTH cs /\ j < LENGTH cs /\ k < LENGTH cs /\
    LENGTH cs < 2 ** 63 /\ LENGTH data < 2 ** 60 /\ decode_three (stream data) d cs i j k = (v, d3, cs3) ==>
    if d3.position <= 8 * LENGTH data then
      ?e'. (!r. y_cabac_2eEngine_2ethree_5fflags_exec_runs e data (n2w p) (MAP context_byte cs) (n2w i) (n2w j) (n2w k) r <=>
                r = (y_Result_3cu32_2c_20i32_3e_c0 (n2w v), e', n2w d3.position, MAP context_byte cs3)) /\
           engine_reads data e' d3.position d3 /\ valid_decoder d3 /\ EVERY valid_context cs3
    else ?e' q states. !r. y_cabac_2eEngine_2ethree_5fflags_exec_runs e data (n2w p) (MAP context_byte cs) (n2w i) (n2w j) (n2w k) r <=>
                           r = (y_Result_3cu32_2c_20i32_3e_c1 0xFFFFFFEAw, e', q, states)
Proof
  rpt strip_tac >> `?n. engine_has data e p d n` by metis_tac [engine_reads_def] >> imp_res_tac has_reads >>
  `n < 2 ** 63 /\ 21n < 2 ** 63` by (qpat_x_assum `n <= 32` mp_tac >> rpt (pop_assum kall_tac) >> simp_tac std_ss [] >> decide_tac) >>
  Cases_on `21 <= n`
  >- (`n - 21 + 21 = n` by decide_tac >>
      qspecl_then [`data`, `e`, `p`, `d`, `cs`, `i`, `j`, `k`, `n - 21`, `v`, `d3`, `cs3`] mp_tac three_cached >> asm_rewrite_tac [] >>
      strip_tac >> asm_rewrite_tac [] >> qexists_tac `g3` >> asm_rewrite_tac [] >>
      run_tac three_rule (enough :: with_arrays)) >>
  `n < 21` by decide_tac >>
  qspecl_then [`data`, `e`, `p`, `d`, `n`, `21`] mp_tac refill_short >> asm_rewrite_tac [DECIDE ``21 <= 25n``] >>
  Cases_on `p + 21 <= 8 * LENGTH data` >> asm_rewrite_tac [] >> strip_tac
  >- (qspecl_then [`data`, `f`, `p`, `d`, `cs`, `i`, `j`, `k`, `j'`, `v`, `d3`, `cs3`] mp_tac three_cached >> asm_rewrite_tac [] >>
      strip_tac >> asm_rewrite_tac [] >> qexists_tac `g3` >> asm_rewrite_tac [] >>
      run_tac three_rule (enough :: with_arrays)) >>
  drule three_parts >> strip_tac >>
  qspecl_then [`data`, `e`, `p`, `d`, `cs`, `i`, `a`, `d1`, `cs1`] mp_tac decide_with >> asm_rewrite_tac [] >>
  disch_then (qx_choosel_then [`g1`, `x`] strip_assume_tac) >>
  `i < LENGTH cs1 /\ j < LENGTH cs1 /\ k < LENGTH cs1` by asm_rewrite_tac [] >>
  qspecl_then [`stream data`, `d1`, `cs1`, `j`, `b`, `d2`, `cs2`] mp_tac with_keeps >> asm_rewrite_tac [] >> strip_tac >>
  `k < LENGTH cs2` by asm_rewrite_tac [] >>
  qspecl_then [`stream data`, `d2`, `cs2`, `k`, `c`, `d3`, `cs3`] mp_tac with_keeps >> asm_rewrite_tac [] >> strip_tac >>
  Cases_on `d1.position <= 8 * LENGTH data`
  >- (qpat_x_assum `if d1.position <= _ then _ else _` mp_tac >> asm_rewrite_tac [] >> strip_tac >>
      qspecl_then [`data`, `g1`, `d1.position`, `d1`, `cs1`, `j`, `b`, `d2`, `cs2`] mp_tac decide_with >> asm_rewrite_tac [] >>
      disch_then (qx_choosel_then [`g2`, `y`] strip_assume_tac) >> Cases_on `d2.position <= 8 * LENGTH data`
      >- (qpat_x_assum `if d2.position <= _ then _ else _` mp_tac >> asm_rewrite_tac [] >> strip_tac >>
          qspecl_then [`data`, `g2`, `d2.position`, `d2`, `cs2`, `k`, `c`, `d3`, `cs3`] mp_tac decide_with >> asm_rewrite_tac [] >>
          disch_then (qx_choosel_then [`g3`, `z`] strip_assume_tac) >> Cases_on `d3.position <= 8 * LENGTH data`
          >- (qpat_x_assum `if d3.position <= _ then _ else _` mp_tac >> asm_rewrite_tac [] >> strip_tac >>
              asm_rewrite_tac [] >> qexists_tac `g3` >> asm_rewrite_tac [] >> run_tac three_rule (enough :: pair_value :: with_arrays)) >>
          qpat_x_assum `if d3.position <= _ then _ else _` mp_tac >> asm_rewrite_tac [] >> strip_tac >>
          map_every qexists_tac [`g3`, `n2w d2.position`, `MAP context_byte cs3`] >> run_tac three_rule (enough :: pair_value :: with_arrays)) >>
      `~(d3.position <= 8 * LENGTH data)` by decide_tac >>
      qpat_x_assum `if d2.position <= _ then _ else _` mp_tac >> asm_rewrite_tac [] >> strip_tac >>
      map_every qexists_tac [`g2`, `n2w d1.position`, `MAP context_byte cs2`] >> run_tac three_rule (enough :: pair_value :: with_arrays)) >>
  `~(d3.position <= 8 * LENGTH data)` by decide_tac >>
  qpat_x_assum `if d1.position <= _ then _ else _` mp_tac >> asm_rewrite_tac [] >> strip_tac >>
  map_every qexists_tac [`g1`, `n2w p`, `MAP context_byte cs1`] >>
  run_tac three_rule (enough :: pair_value :: with_arrays)
QED
Theorem pair_parts:
  !bits d cs i j v d2 cs2. decode_pair bits d cs i j = (v, d2, cs2) ==>
    ?a d1 cs1. decode_with bits d cs i = (a, d1, cs1) /\
      (if a = 0 then v = 0 /\ d1 = d2 /\ cs1 = cs2 else ?b. decode_with bits d1 cs1 j = (b, d2, cs2) /\ v = 1 + b)
Proof
  rpt gen_tac >> `?a d1 cs1. decode_with bits d cs i = (a, d1, cs1)` by metis_tac [PAIR] >>
  `?b d3 cs3. decode_with bits d1 cs1 j = (b, d3, cs3)` by metis_tac [PAIR] >>
  asm_simp_tac (srw_ss()) [decode_pair_def, LET_THM] >> COND_CASES_TAC >> strip_tac >> full_simp_tac (srw_ss()) []
QED
Theorem pair_cached:
  !data g p d cs i j m v d2 cs2.
    engine_has data g p d (m + 14) /\ valid_decoder d /\ EVERY valid_context cs /\ i < LENGTH cs /\ j < LENGTH cs /\
    LENGTH data < 2 ** 60 /\ decode_pair (stream data) d cs i j = (v, d2, cs2) ==>
    ?a x g1 q1 cs1.
      (!r. y_cabac_2eEngine_2ecached_5fdecision_exec_runs g (n2w p) (context_byte (EL i cs)) r <=> r = (n2w a, g1, q1, context_byte x)) /\
      LUPDATE x i cs = cs1 /\ LENGTH cs1 = LENGTH cs /\ d2.position <= 8 * LENGTH data /\ valid_decoder d2 /\ EVERY valid_context cs2 /\
      (if a = 0 then v = 0 /\ q1 = n2w d2.position /\ cs1 = cs2 /\ engine_reads data g1 d2.position d2
       else a = 1 /\ ?b y g2.
         (!r. y_cabac_2eEngine_2ecached_5fdecision_exec_runs g1 q1 (context_byte (EL j cs1)) r <=>
              r = (n2w b, g2, n2w d2.position, context_byte y)) /\
         LUPDATE y j cs1 = cs2 /\ b < 2 /\ v = 1 + b /\ engine_reads data g2 d2.position d2)
Proof
  rpt strip_tac >> drule pair_parts >> strip_tac >> `m + 14 = m + 7 + 7` by decide_tac >> pop_assum SUBST_ALL_TAC >>
  qspecl_then [`data`, `g`, `p`, `d`, `cs`, `i`, `m + 7`, `a`, `d1`, `cs1`] mp_tac cached_with >> asm_rewrite_tac [] >>
  disch_then (qx_choosel_then [`g1`, `j1`, `x`] strip_assume_tac) >>
  map_every qexists_tac [`a`, `x`, `g1`, `n2w d1.position`, `cs1`] >> drule has_reads >> strip_tac >> Cases_on `a = 0`
  >- (qpat_x_assum `if a = 0 then _ else _` mp_tac >> asm_rewrite_tac [] >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> asm_rewrite_tac [] >>
      qpat_x_assum `d1.position + _ <= _` mp_tac >> rpt (pop_assum kall_tac) >> decide_tac) >>
  qpat_x_assum `if a = 0 then _ else _` mp_tac >> asm_rewrite_tac [] >> strip_tac >>
  `a = 1` by (qpat_x_assum `a < 2` mp_tac >> qpat_x_assum `a <> 0` mp_tac >> rpt (pop_assum kall_tac) >> decide_tac) >>
  `m + 7 + j1 = m + j1 + 7 /\ j < LENGTH cs1` by (conj_tac >- decide_tac >> asm_rewrite_tac []) >>
  qpat_x_assum `m + 7 + j1 = _` SUBST_ALL_TAC >>
  qspecl_then [`data`, `g1`, `d1.position`, `d1`, `cs1`, `j`, `m + j1`, `b`, `d2`, `cs2`] mp_tac cached_with >> asm_rewrite_tac [] >>
  disch_then (qx_choosel_then [`g2`, `j2`, `y`] strip_assume_tac) >>
  qpat_x_assum `engine_has _ g2 _ _ _` (strip_assume_tac o MATCH_MP has_reads) >> asm_rewrite_tac [DECIDE ``1 <> 0n``] >>
  conj_tac >- (qpat_x_assum `d2.position + _ <= _` mp_tac >> rpt (pop_assum kall_tac) >> decide_tac) >>
  map_every qexists_tac [`b`, `y`, `g2`] >> asm_rewrite_tac []
QED
val pair_rule = DB.fetch "YugoExport" "y_cabac_2eEngine_2eflag_5fpair_exec_runs_eq";
val pair_steps = enough :: pair_value :: with_arrays;
Theorem flag_pair_decodes:
  !data e p d cs i j v d2 cs2.
    engine_reads data e p d /\ valid_decoder d /\ EVERY valid_context cs /\ i < LENGTH cs /\ j < LENGTH cs /\
    LENGTH cs < 2 ** 63 /\ LENGTH data < 2 ** 60 /\ decode_pair (stream data) d cs i j = (v, d2, cs2) ==>
    if d2.position <= 8 * LENGTH data then
      ?e'. (!r. y_cabac_2eEngine_2eflag_5fpair_exec_runs e data (n2w p) (MAP context_byte cs) (n2w i) (n2w j) r <=>
                r = (y_Result_3ci64_2c_20i32_3e_c0 (n2w v), e', n2w d2.position, MAP context_byte cs2)) /\
           engine_reads data e' d2.position d2 /\ valid_decoder d2 /\ EVERY valid_context cs2
    else ?e' q states. !r. y_cabac_2eEngine_2eflag_5fpair_exec_runs e data (n2w p) (MAP context_byte cs) (n2w i) (n2w j) r <=>
                           r = (y_Result_3ci64_2c_20i32_3e_c1 0xFFFFFFEAw, e', q, states)
Proof
  rpt strip_tac >> `?n. engine_has data e p d n` by metis_tac [engine_reads_def] >> imp_res_tac has_reads >>
  `n < 2 ** 63 /\ 14n < 2 ** 63` by (qpat_x_assum `n <= 32` mp_tac >> rpt (pop_assum kall_tac) >> simp_tac std_ss [] >> decide_tac) >>
  Cases_on `14 <= n`
  >- (`n - 14 + 14 = n` by decide_tac >>
      qspecl_then [`data`, `e`, `p`, `d`, `cs`, `i`, `j`, `n - 14`, `v`, `d2`, `cs2`] mp_tac pair_cached >> asm_rewrite_tac [] >>
      strip_tac >> asm_rewrite_tac [] >> qpat_x_assum `if a = 0 then _ else _` mp_tac >> COND_CASES_TAC >> strip_tac
      >- (qexists_tac `g1` >> qpat_x_assum `a = 0` SUBST_ALL_TAC >> asm_rewrite_tac [] >> run_tac pair_rule pair_steps) >>
      qexists_tac `g2` >> qpat_x_assum `a = 1` SUBST_ALL_TAC >> asm_rewrite_tac [] >> run_tac pair_rule pair_steps) >>
  `n < 14` by decide_tac >>
  qspecl_then [`data`, `e`, `p`, `d`, `n`, `14`] mp_tac refill_short >> asm_rewrite_tac [DECIDE ``14 <= 25n``] >>
  Cases_on `p + 14 <= 8 * LENGTH data` >> asm_rewrite_tac [] >> strip_tac
  >- (qspecl_then [`data`, `f`, `p`, `d`, `cs`, `i`, `j`, `j'`, `v`, `d2`, `cs2`] mp_tac pair_cached >> asm_rewrite_tac [] >>
      strip_tac >> asm_rewrite_tac [] >> qpat_x_assum `if a = 0 then _ else _` mp_tac >> COND_CASES_TAC >> strip_tac
      >- (qexists_tac `g1` >> qpat_x_assum `a = 0` SUBST_ALL_TAC >> asm_rewrite_tac [] >> run_tac pair_rule pair_steps) >>
      qexists_tac `g2` >> qpat_x_assum `a = 1` SUBST_ALL_TAC >> asm_rewrite_tac [] >> run_tac pair_rule pair_steps) >>
  drule pair_parts >> strip_tac >>
  qspecl_then [`data`, `e`, `p`, `d`, `cs`, `i`, `a`, `d1`, `cs1`] mp_tac decide_with >> asm_rewrite_tac [] >>
  disch_then (qx_choosel_then [`g1`, `x`] strip_assume_tac) >>
  qpat_x_assum `if d1.position <= _ then _ else _` mp_tac >> qpat_x_assum `if a = 0 then _ else _` mp_tac >> Cases_on `a = 0`
  >- (qpat_x_assum `a = 0` SUBST_ALL_TAC >> rewrite_tac [] >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
      COND_CASES_TAC >> asm_rewrite_tac [] >> strip_tac
      >- (qexists_tac `g1` >> asm_rewrite_tac [] >> run_tac pair_rule pair_steps) >>
      map_every qexists_tac [`g1`, `n2w p`, `MAP context_byte (LUPDATE x i cs)`] >> run_tac pair_rule pair_steps) >>
  `a = 1` by (qpat_x_assum `a < 2` mp_tac >> qpat_x_assum `a <> 0` mp_tac >> rpt (pop_assum kall_tac) >> decide_tac) >>
  qpat_x_assum `a = 1` SUBST_ALL_TAC >> asm_rewrite_tac [DECIDE ``1 <> 0n``] >> strip_tac >> `j < LENGTH cs1` by asm_rewrite_tac [] >>
  qspecl_then [`stream data`, `d1`, `cs1`, `j`, `b`, `d2`, `cs2`] mp_tac with_keeps >> asm_rewrite_tac [] >> strip_tac >>
  Cases_on `d1.position <= 8 * LENGTH data` >> asm_rewrite_tac [] >> strip_tac
  >- (qspecl_then [`data`, `g1`, `d1.position`, `d1`, `cs1`, `j`, `b`, `d2`, `cs2`] mp_tac decide_with >> asm_rewrite_tac [] >>
      disch_then (qx_choosel_then [`g2`, `y`] strip_assume_tac) >> qpat_x_assum `if d2.position <= _ then _ else _` mp_tac >>
      COND_CASES_TAC >> asm_rewrite_tac [] >> strip_tac
      >- (qexists_tac `g2` >> asm_rewrite_tac [] >> run_tac pair_rule pair_steps) >>
      map_every qexists_tac [`g2`, `n2w d1.position`, `MAP context_byte cs2`] >> run_tac pair_rule pair_steps) >>
  `~(d2.position <= 8 * LENGTH data)` by (qpat_x_assum `~(d1.position <= _)` mp_tac >> qpat_x_assum `d1.position <= _` mp_tac >>
     rpt (pop_assum kall_tac) >> decide_tac) >> asm_rewrite_tac [] >>
  map_every qexists_tac [`g1`, `n2w p`, `MAP context_byte cs1`] >> run_tac pair_rule pair_steps
QED
val _ = export_theory();
