open HolKernel Parse boolLib bossLib arithmeticTheory listTheory pairTheory wordsTheory wordsLib integerTheory integer_wordTheory intLib;
open YugoTypesTheory YugoExportTheory YugoExecTheory YugoExecLibTheory;
open CabacSpecTheory CabacBypassSpecTheory CabacBinsSpecTheory CabacAlgTheory CabacStepTheory CabacStreamTheory CabacCacheTheory;
open CabacEngineRefillTheory CabacBypassTheory CabacStartTheory CabacIntervalTheory CabacShiftTheory CabacChooseTheory CabacDecisionTheory;
val _ = new_theory "CabacCached";
val _ = intLib.deprecate_int ();
val flip = rpt gen_tac >> rewrite_tac [FST, SND] >> MATCH_ACCEPT_TAC EQ_SYM_EQ;

Theorem has_count:
  !data e p d k. engine_reads data e p d /\ y_cabac_2eEngine_field_available_5f e = n2w k /\ k <= 32 ==> engine_has data e p d k
Proof
  rewrite_tac [engine_reads_def] >> rpt strip_tac >>
  `k' <= 32 /\ y_cabac_2eEngine_field_available_5f e = n2w k'` by full_simp_tac bool_ss [engine_has_def, cached_def] >>
  `(n2w k : word64) = n2w k'` by metis_tac [] >>
  `k MOD dimword (:64) = k' MOD dimword (:64)` by metis_tac [n2w_11] >>
  `k < dimword (:64) /\ k' < dimword (:64)` by (rewrite_tac [dimword_64] >> decide_tac) >>
  `k = k'` by metis_tac [LESS_MOD] >> asm_rewrite_tac []
QED
Theorem has_reads:
  !data e p d k. engine_has data e p d k ==>
    engine_reads data e p d /\ y_cabac_2eEngine_field_available_5f e = n2w k /\ k <= 32 /\ p + k <= 8 * LENGTH data
Proof
  rewrite_tac [engine_reads_def] >> rpt strip_tac >> (metis_tac [] ORELSE full_simp_tac bool_ss [engine_has_def, cached_def])
QED
Theorem split_parts:
  !bits d c bin d1 c1. valid_decoder d /\ valid_context c /\ decode_decision bits d c = (bin, d1, c1) ==>
    ?x off n. split d c = (bin, x, off, n, c1) /\ n <= 7 /\ 256 <= x * 2 ** n /\ x * 2 ** n < 512 /\ off < x /\
              d1 = moved bits x off d.position n
Proof
  rewrite_tac [valid_context_def, valid_decoder_def] >> rpt gen_tac >> strip_tac >>
  `?b x off n k. split d c = (b, x, off, n, k)` by metis_tac [PAIR] >>
  qspecl_then [`bits`, `d`, `c`, `b`, `x`, `off`, `n`, `k`] mp_tac split_decides >> asm_rewrite_tac [PAIR_EQ] >> strip_tac >>
  map_every qexists_tac [`x`, `off`, `n`] >> asm_rewrite_tac []
QED
Theorem decision_valid:
  !bits d c bin d1 c1. valid_decoder d /\ valid_context c /\ decode_decision bits d c = (bin, d1, c1) ==>
    valid_decoder d1 /\ valid_context c1 /\ bin < 2 /\ d.position <= d1.position
Proof
  rpt gen_tac >> strip_tac >> drule_all split_parts >> strip_tac >>
  `d1.position = d.position + n` by asm_simp_tac (srw_ss()) [moved_def] >>
  `valid_decoder d1` by (asm_rewrite_tac [] >> match_mp_tac moved_valid >> asm_rewrite_tac []) >>
  `(c1 = after_mps c \/ c1 = after_lps c) /\ (bin = c.valMPS \/ bin = 1 - c.valMPS)` by
    (qpat_x_assum `split _ _ = _` mp_tac >> rewrite_tac [split_def, LET_THM] >> BETA_TAC >> COND_CASES_TAC >> rewrite_tac [PAIR_EQ] >>
     rpt strip_tac >> asm_rewrite_tac []) >>
  full_simp_tac bool_ss [valid_context_def] >> imp_res_tac next_context >> asm_rewrite_tac [] >> decide_tac
QED
Theorem cached_decides:
  !data e p d c k bin d1 c1.
    engine_has data e p d (k + 7) /\ valid_decoder d /\ valid_context c /\ LENGTH data < 2 ** 60 /\
    decode_decision (stream data) d c = (bin, d1, c1) ==>
    ?f j. (!r. y_cabac_2eEngine_2ecached_5fdecision_exec_runs e (n2w p) (context_byte c) r <=>
               r = (n2w bin, f, n2w d1.position, context_byte c1)) /\ engine_has data f d1.position d1 (k + j)
Proof
  rpt strip_tac >> drule_all split_parts >> strip_tac >> imp_res_tac has_reads >>
  imp_res_tac engine_position >> qpat_x_assum `d.position = p` (SUBST_ALL_TAC o GSYM) >>
  qspecl_then [`data`, `e`, `d.position`, `d`, `c`, `bin`, `x`, `off`, `n`, `c1`] mp_tac interval_runs >>
  asm_rewrite_tac [GSYM valid_context_def] >>
  `c.pStateIdx < 64 /\ c.valMPS < 2` by full_simp_tac bool_ss [valid_context_def] >> asm_rewrite_tac [] >>
  disch_then (qx_choose_then `f` strip_assume_tac) >>
  `(off + 1) * 2 ** n <= 512` by metis_tac [scaled_room] >>
  qabbrev_tac `g = <| range := x * 2 ** n; offset := off; position := d.position |>` >>
  `g.offset = off` by simp [Abbr `g`] >>
  `(moved (stream data) x off d.position n).position = d.position + n` by simp [moved_def] >>
  `k + (7 - n) + n = k + 7` by decide_tac >>
  `engine_has data f d.position g (k + (7 - n) + n)` by (match_mp_tac has_count >> asm_rewrite_tac []) >>
  qspecl_then [`data`, `f`, `d.position`, `g`, `k + (7 - n)`, `n`] mp_tac consume_many >> asm_rewrite_tac [] >>
  `more_bits (stream data) g n = moved (stream data) x off d.position n` by (qunabbrev_tac `g` >> rewrite_tac [more_moved]) >>
  asm_rewrite_tac [] >>
  disch_then (qx_choose_then `h` strip_assume_tac) >> qexists_tac `h` >> qexists_tac `7 - n` >> asm_rewrite_tac [] >>
  asm_simp_tac bool_ss [DB.fetch "YugoExport" "y_cabac_2eEngine_2ecached_5fdecision_exec_runs_eq", decision_fields, ygx_result_11, FST, SND,
    UNWIND_THM1, UNWIND_THM2] >> flip
QED
Theorem with_parts:
  !bits d cs i bin d1 cs1. decode_with bits d cs i = (bin, d1, cs1) ==>
    ?c1. decode_decision bits d (EL i cs) = (bin, d1, c1) /\ cs1 = LUPDATE c1 i cs
Proof
  rpt gen_tac >> `?b f c. decode_decision bits d (EL i cs) = (b, f, c)` by metis_tac [PAIR] >>
  asm_simp_tac (srw_ss()) [decode_with_def, LET_THM]
QED
Theorem with_context:
  !bits d cs i bin d1 cs1. valid_decoder d /\ EVERY valid_context cs /\ i < LENGTH cs /\ decode_with bits d cs i = (bin, d1, cs1) ==>
    ?c1. decode_decision bits d (EL i cs) = (bin, d1, c1) /\ cs1 = LUPDATE c1 i cs /\ valid_context (EL i cs) /\
         valid_decoder d1 /\ EVERY valid_context cs1 /\ LENGTH cs1 = LENGTH cs /\ bin < 2 /\ d.position <= d1.position
Proof
  rpt gen_tac >> strip_tac >> `valid_context (EL i cs)` by full_simp_tac bool_ss [EVERY_EL] >>
  drule with_parts >> strip_tac >> qexists_tac `c1` >>
  qspecl_then [`bits`, `d`, `EL i cs`, `bin`, `d1`, `c1`] mp_tac decision_valid >> asm_rewrite_tac [] >> strip_tac >>
  asm_rewrite_tac [LENGTH_LUPDATE, EVERY_EL] >> rpt strip_tac >> asm_simp_tac bool_ss [EL_LUPDATE] >> COND_CASES_TAC >>
  asm_rewrite_tac [] >> full_simp_tac bool_ss [EVERY_EL]
QED
Theorem with_keeps:
  !bits d cs i bin d1 cs1. valid_decoder d /\ EVERY valid_context cs /\ i < LENGTH cs /\ decode_with bits d cs i = (bin, d1, cs1) ==>
    valid_decoder d1 /\ EVERY valid_context cs1 /\ LENGTH cs1 = LENGTH cs /\ bin < 2 /\ d.position <= d1.position
Proof
  rpt gen_tac >> strip_tac >> drule_all with_context >> strip_tac >> full_simp_tac bool_ss []
QED
Theorem array_steps:
  !cs i c. i < LENGTH cs /\ LENGTH cs < 2 ** 63 ==>
    ygx_span_index (0, LENGTH cs) (ygx_value T (n2w i : word64)) = YgxOk (&i) /\
    ygx_get (MAP context_byte cs) (&i) = YgxOk (context_byte (EL i cs)) /\
    ygx_set (MAP context_byte cs) (&i) (context_byte c) = YgxOk (MAP context_byte (LUPDATE c i cs))
Proof
  rpt gen_tac >> strip_tac >> `i < 2 ** 63` by metis_tac [LESS_TRANS] >>
  asm_simp_tac bool_ss [int_of, ygx_span_index_def, ygx_get_def, ygx_set_def, INT_POS, INT_LT, LENGTH_MAP, NUM_OF_INT, EL_MAP,
    INT_ADD_LID, LUPDATE_MAP]
QED
Theorem full_span:
  !cs. ygx_span_range (MAP context_byte cs) = (0, LENGTH cs)
Proof
  rewrite_tac [ygx_span_range_def, LENGTH_MAP]
QED
Theorem cached_with:
  !data e p d cs i k bin d1 cs1.
    engine_has data e p d (k + 7) /\ valid_decoder d /\ EVERY valid_context cs /\ i < LENGTH cs /\ LENGTH data < 2 ** 60 /\
    decode_with (stream data) d cs i = (bin, d1, cs1) ==>
    ?f j x. (!r. y_cabac_2eEngine_2ecached_5fdecision_exec_runs e (n2w p) (context_byte (EL i cs)) r <=>
                 r = (n2w bin, f, n2w d1.position, context_byte x)) /\
            LUPDATE x i cs = cs1 /\ engine_has data f d1.position d1 (k + j) /\
            valid_decoder d1 /\ EVERY valid_context cs1 /\ LENGTH cs1 = LENGTH cs /\ bin < 2
Proof
  rpt strip_tac >> qspecl_then [`stream data`, `d`, `cs`, `i`, `bin`, `d1`, `cs1`] mp_tac with_context >> asm_rewrite_tac [] >> strip_tac >>
  qspecl_then [`data`, `e`, `p`, `d`, `EL i cs`, `k`, `bin`, `d1`, `c1`] mp_tac cached_decides >> asm_rewrite_tac [] >> strip_tac >>
  map_every qexists_tac [`f`, `j`, `c1`] >> asm_rewrite_tac []
QED
Theorem decide_with:
  !data e p d cs i bin d1 cs1.
    engine_reads data e p d /\ valid_decoder d /\ EVERY valid_context cs /\ i < LENGTH cs /\ LENGTH data < 2 ** 60 /\
    decode_with (stream data) d cs i = (bin, d1, cs1) ==>
    ?f x. LUPDATE x i cs = cs1 /\ valid_decoder d1 /\ EVERY valid_context cs1 /\ LENGTH cs1 = LENGTH cs /\ bin < 2 /\ p <= d1.position /\
          (if d1.position <= 8 * LENGTH data then
             (!r. y_cabac_2eEngine_2edecision_exec_runs e data (n2w p) (context_byte (EL i cs)) r <=>
                  r = (y_Result_3ci64_2c_20i32_3e_c0 (n2w bin), f, n2w d1.position, context_byte x)) /\ engine_reads data f d1.position d1
           else !r. y_cabac_2eEngine_2edecision_exec_runs e data (n2w p) (context_byte (EL i cs)) r <=>
                    r = (y_Result_3ci64_2c_20i32_3e_c1 0xFFFFFFEAw, f, n2w p, context_byte x))
Proof
  rpt strip_tac >> qspecl_then [`stream data`, `d`, `cs`, `i`, `bin`, `d1`, `cs1`] mp_tac with_context >> asm_rewrite_tac [] >> strip_tac >>
  imp_res_tac engine_position >>
  qspecl_then [`data`, `e`, `p`, `d`, `EL i cs`, `bin`, `d1`, `c1`] mp_tac decision_decodes >>
  asm_rewrite_tac [GSYM valid_context_def] >> `(EL i cs).pStateIdx < 64 /\ (EL i cs).valMPS < 2` by full_simp_tac bool_ss [valid_context_def] >>
  asm_rewrite_tac [] >> COND_CASES_TAC >> strip_tac >> map_every qexists_tac [`e'`, `c1`] >> asm_rewrite_tac [] >> metis_tac []
QED
val _ = export_theory();
