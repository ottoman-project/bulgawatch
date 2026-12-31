open HolKernel Parse boolLib bossLib arithmeticTheory listTheory pairTheory wordsTheory wordsLib integerTheory integer_wordTheory intLib;
open YugoTypesTheory YugoExportTheory YugoExecTheory YugoExecLibTheory;
open CabacSpecTheory CabacAlgTheory CabacStreamTheory CabacReferenceTheory CabacCacheTheory CabacWindowTheory CabacRefillReferenceTheory CabacSwitchTheory CabacRunLib;
open CabacEngineRefillTheory CabacBypassTheory CabacWindowBypassTheory CabacStartTheory CabacChooseTheory;
val _ = new_theory "CabacHandover";
val _ = intLib.deprecate_int ();
fun rule name = DB.fetch "YugoExport" (name ^ "_exec_runs_eq");
val load_runs = DB.fetch "CabacRefillReference" "load_runs";
val low_three = DB.fetch "CabacEngineRefill" "low_three";

Definition window_has_def:
  window_has data w d u <=> window_reads (stream data) w d u /\ d.position + (55 - u) <= 8 * LENGTH data
End
Theorem state_fields:
  (!a b. y_tuple_28u32_3bu64_3b_29_field_0 (y_tuple_28u32_3bu64_3b_29_mk a b) = a) /\
  (!a b. y_tuple_28u32_3bu64_3b_29_field_1 (y_tuple_28u32_3bu64_3b_29_mk a b) = b)
Proof
  rpt conj_tac >> rpt gen_tac >> EVAL_TAC
QED
Theorem top_offset:
  !(w:word64) t. w2n w DIV 2 ** 32 = t /\ t < 512 ==>
    ygx_shift T F F w (32w : word64) = YgxOk (n2w t) /\ (ygx_cast F F T (n2w t : word64) : word32 ygx_result) = YgxOk (n2w t)
Proof
  rpt gen_tac >> strip_tac >> `t < 18446744073709551616 /\ t < 2 ** 32 /\ 32n < 64` by (simp_tac std_ss [] >> decide_tac) >>
  `w >>> 32 = n2w t` by (rewrite_tac [GSYM w2n_11, w2n_lsr, w2n_n2w, dimword_64] >> asm_simp_tac bool_ss [LESS_MOD]) >>
  `w2n (n2w t : word64) = t` by (rewrite_tac [w2n_n2w, dimword_64] >> asm_simp_tac bool_ss [LESS_MOD]) >>
  asm_simp_tac bool_ss [shift_right, ygx_cast_def, LET_THM, ygx_value_def, i2w_num, fits_num, dimindex_32]
QED
Theorem high_word:
  !(w:word32) a. w2n w = a /\ a < 512 ==>
    (w2w w : word64) << 55 = n2w (a * 2 ** 55) /\ w2n (n2w (a * 2 ** 55) : word64) = a * 2 ** 55
Proof
  rpt gen_tac >> strip_tac >> conj_tac
  >- (asm_rewrite_tac [w2w_def, WORD_MUL_LSL, word_mul_n2w] >> AP_TERM_TAC >> MATCH_ACCEPT_TAC MULT_COMM) >>
  `a * 2 ** 55 < 512 * 2 ** 55` by asm_rewrite_tac [LT_MULT_RCANCEL, two_positive] >>
  `512n * 2 ** 55 = dimword (:64)` by EVAL_TAC >> rewrite_tac [w2n_n2w] >> match_mp_tac LESS_MOD >> metis_tac []
QED
Theorem distance_word:
  !(w:word32) r t. w2n w = r /\ t < r /\ r < 512 ==> w2n (w - 1w - n2w t) = r - 1 - t
Proof
  rpt strip_tac >> `1 <= r /\ t <= r - 1 /\ t < 2 ** 32` by (simp_tac std_ss [] >> decide_tac) >>
  `w2n (1w : word32) = 1` by EVAL_TAC >>
  `w2n (n2w t : word32) = t` by (rewrite_tac [w2n_n2w, dimword_32] >> match_mp_tac LESS_MOD >> full_simp_tac std_ss []) >>
  `w2n (w - 1w) = r - 1` by metis_tac [sub_value] >> metis_tac [sub_value]
QED
Theorem state_runs:
  !data e p d. engine_reads data e p d /\ valid_decoder d ==>
    ?g. (!r. y_cabac_2eEngine_2eresidual_5fwindow_5fstate_exec_runs e r <=>
             r = y_tuple_28u32_3bu64_3b_29_mk (y_cabac_2eEngine_field_range_5f e) g) /\
        window (stream data) d.range (w2n g) 55 d.offset d.position
Proof
  rewrite_tac [engine_reads_def, engine_has_def, valid_decoder_def] >> rpt strip_tac >> imp_res_tac cached_offset >>
  `d.offset < 512` by decide_tac >>
  qexists_tac `n2w ((d.range - 1 - d.offset) * 2 ** 55)` >>
  `d.range - 1 - d.offset < 512` by decide_tac >>
  drule_all distance_word >> strip_tac >> drule_all high_word >> strip_tac >> drule_all top_offset >> strip_tac >>
  `55n < 64` by decide_tac >> conj_tac
  >- run_tac (rule "y_cabac_2eEngine_2eresidual_5fwindow_5fstate") [plain_sub, widen, shift_left, ygx_result_11] >>
  asm_simp_tac bool_ss [window_enter]
QED
Theorem place_fits:
  !q (l:num). q DIV 8 + 8 <= l /\ l < 2 ** 60 ==> q < 2 ** 63 /\ q DIV 8 < 2 ** 63 /\ q MOD 8 < 64 /\ q + 55 <= 8 * l
Proof
  rpt gen_tac >> strip_tac >> strip_assume_tac (Q.SPEC `q` eighths) >>
  qabbrev_tac `a = q DIV 8` >> qabbrev_tac `b = q MOD 8` >> rpt (qpat_x_assum `Abbrev _` kall_tac) >>
  qpat_x_assum `l < _` mp_tac >> simp_tac std_ss [] >> strip_tac >> decide_tac
QED
Theorem refill_decodes:
  !data a n g u v p d. window (stream data) d.range (w2n g) v d.offset d.position /\ w2n n = d.range /\ p + u = d.position /\
      d.position DIV 8 + 8 <= LENGTH data /\ LENGTH data < 2 ** 60 ==>
    ?w. (!r. y_avc_5fcabac_5fscan_2eResidualWindow_2erefill_exec_runs (y_avc_5fcabac_5fscan_2eResidualWindow_mk a n g (n2w u)) data (n2w p) r <=>
             r = (w, n2w d.position)) /\
        y_avc_5fcabac_5fscan_2eResidualWindow_field_active w = a /\ window_has data w d 0
Proof
  rpt strip_tac >> qabbrev_tac `word = ygx_bytes_word (TAKE 8 (DROP (d.position DIV 8) data)) : word64` >>
  drule_all place_fits >> strip_tac >> `55n < 64 /\ 9n < 64` by decide_tac >>
  `(511w : word64) << 55 = 0xff80000000000000w /\ (ygx_cast F F T (511w : word64) : word64 ygx_result) = YgxOk 511w /\
   (ygx_cast F F T (511w : word32) : word64 ygx_result) = YgxOk 511w` by (rpt conj_tac >> EVAL_TAC) >>
  `w2n (n2w (d.position MOD 8) : word64) = d.position MOD 8` by
    (rewrite_tac [w2n_n2w, dimword_64] >> match_mp_tac LESS_MOD >> match_mp_tac LESS_TRANS >> qexists_tac `64` >>
     asm_rewrite_tac [] >> simp_tac std_ss []) >>
  qexists_tac `y_avc_5fcabac_5fscan_2eResidualWindow_mk a n (refill_word g word (n2w d.position)) 0w` >> rpt conj_tac
  >- (rewrite_tac [refill_word_def, low_three] >>
      asm_rewrite_tac [] >>
      run_tac (rule "y_avc_5fcabac_5fscan_2eResidualWindow_2erefill") [int_add, int_eighth, load_runs, low_three, cast_count,
        shift_left, shift_right, window_fields, ygx_result_11])
  >- rewrite_tac [window_fields] >>
  asm_rewrite_tac [window_has_def, window_reads_def, window_fields, SUB_0] >>
  match_mp_tac refill_keeps_window >> qexists_tac `v` >> qunabbrev_tac `word` >> asm_rewrite_tac []
QED
Theorem open_window_decodes:
  !data e p d. engine_reads data e p d /\ valid_decoder d /\ p DIV 8 + 8 <= LENGTH data /\ LENGTH data < 2 ** 60 ==>
    ?w. (!r. y_avc_5fcabac_5fscan_2eopen_5fwindow_exec_runs e data (n2w p) r <=> r = (w, n2w p)) /\
        y_avc_5fcabac_5fscan_2eResidualWindow_field_active w /\ window_has data w d 0
Proof
  rpt strip_tac >> drule_all state_runs >> strip_tac >>
  `d.position = p /\ w2n (y_cabac_2eEngine_field_range_5f e) = d.range` by metis_tac [engine_reads_def, engine_has_def] >>
  qpat_x_assum `d.position = p` (SUBST_ALL_TAC o SYM) >>
  qspecl_then [`data`, `T`, `y_cabac_2eEngine_field_range_5f e`, `g`, `0`, `55`, `d.position`, `d`] mp_tac refill_decodes >>
  asm_rewrite_tac [ADD_CLAUSES] >> strip_tac >>
  qexists_tac `w` >> asm_rewrite_tac [] >>
  run_tac (rule "y_avc_5fcabac_5fscan_2eopen_5fwindow") [state_fields, ygx_result_11, FST, SND]
QED
Theorem int_eighths:
  !a. a < 2 ** 63 ==> ygx_divrem F T (n2w a : word64) (8w : word64) = YgxOk (n2w (a DIV 8))
Proof
  rpt strip_tac >> `8n < 2 ** 63 /\ a DIV 8 < 2 ** 63` by
    (conj_tac >- simp_tac std_ss [] >> match_mp_tac LESS_EQ_LESS_TRANS >> qexists_tac `a` >> asm_rewrite_tac [] >>
     match_mp_tac DIV_LESS_EQ >> decide_tac) >>
  `~((&a : int) < 0) /\ ~((8 : int) < 0) /\ (8 : int) <> 0` by intLib.ARITH_TAC >>
  asm_simp_tac bool_ss [ygx_divrem_def, int_of, LET_THM, ygx_quot_def, INT_ABS_NUM, NUM_OF_INT, fits_int, dimindex_64, i2w_num]
QED
Theorem int_less:
  !a b. a < 2 ** 63 /\ b < 2 ** 63 ==>
    (ygx_value T (n2w a : word64) < ygx_value T (n2w b : word64) <=> a < b) /\
    (ygx_value T (n2w a : word64) > ygx_value T (n2w b : word64) <=> b < a) /\
    (ygx_value T (n2w a : word64) <= ygx_value T (n2w b : word64) <=> a <= b)
Proof
  rpt gen_tac >> strip_tac >> asm_simp_tac bool_ss [int_of, INT_LT, INT_LE, int_gt]
QED
Theorem level_window_decodes:
  !data e p d n. engine_reads data e p d /\ valid_decoder d /\ 0 < n /\ n <= 64 /\ LENGTH data < 2 ** 60 ==>
    if LENGTH data - p DIV 8 < 8 + (99 * n + 7) DIV 8 then
      ?w. (!r. y_avc_5fcabac_5fscan_2elevel_5fwindow_exec_runs e data (n2w p) (n2w n) r <=> r = (w, n2w p)) /\
          ~y_avc_5fcabac_5fscan_2eResidualWindow_field_active w
    else
      ?w. (!r. y_avc_5fcabac_5fscan_2elevel_5fwindow_exec_runs e data (n2w p) (n2w n) r <=> r = (w, n2w p)) /\
          y_avc_5fcabac_5fscan_2eResidualWindow_field_active w /\ window_has data w d 0
Proof
  rpt strip_tac >>
  `p <= 8 * LENGTH data` by (`?k. p + k <= 8 * LENGTH data` by metis_tac [engine_reads_def, engine_has_def] >> decide_tac) >>
  `p DIV 8 <= LENGTH data` by (`p DIV 8 * 8 + p MOD 8 = p` by metis_tac [eighths] >> decide_tac) >>
  qabbrev_tac `q = (99 * n + 7) DIV 8` >>
  `q <= 792` by (qunabbrev_tac `q` >> asm_simp_tac std_ss [DIV_LE_X] >> decide_tac) >>
  `LENGTH data < 2 ** 63 /\ p < 2 ** 63 /\ LENGTH data - p DIV 8 < 2 ** 63 /\ 8 + q < 2 ** 63 /\ 99 * n < 2 ** 63 /\
   99n < 2 ** 63 /\ n < 2 ** 63 /\ 99 * n + 7 < 2 ** 63 /\ 0n < 2 ** 63 /\ 64n < 2 ** 63` by
    (qpat_x_assum `Abbrev _` kall_tac >> full_simp_tac std_ss [] >> decide_tac) >>
  Cases_on `LENGTH data - p DIV 8 < 8 + q` >> asm_rewrite_tac []
  >- (qexists_tac `y_avc_5fcabac_5fscan_2eResidualWindow_mk F 510w 0w 0w` >> asm_rewrite_tac [window_fields] >>
      run_tac (rule "y_avc_5fcabac_5fscan_2elevel_5fwindow") [int_less, int_eighth, ygx_span_count_def, CabacEngineRefillTheory.int_sub,
        int_mul, int_add, int_eighths, ygx_result_11]) >>
  `p DIV 8 + 8 <= LENGTH data` by decide_tac >> drule_all open_window_decodes >> strip_tac >>
  qexists_tac `w` >> asm_rewrite_tac [] >>
  run_tac (rule "y_avc_5fcabac_5fscan_2elevel_5fwindow") [int_less, int_eighth, ygx_span_count_def, CabacEngineRefillTheory.int_sub,
    int_mul, int_add, int_eighths, ygx_result_11, FST, SND]
QED
Theorem left_word:
  !(n:word32) (g:word64) r. w2n n = r /\ r < 512 /\ w2n g < r * 2 ** 55 ==>
    w2n ((w2w n << 55 - 1w - g) >>> 23) = (r * 2 ** 55 - 1 - w2n g) DIV 2 ** 23
Proof
  rpt strip_tac >> drule_all high_word >> strip_tac >> rewrite_tac [w2n_lsr] >> AP_THM_TAC >> AP_TERM_TAC >>
  asm_rewrite_tac [] >> qabbrev_tac `h = r * 2 ** 55` >> `1 <= h /\ w2n g <= h - 1` by decide_tac >>
  `w2n (1w : word64) = 1` by EVAL_TAC >> `w2n (n2w h - 1w : word64) = h - 1` by metis_tac [sub_value] >> metis_tac [sub_value]
QED
Theorem resume_decodes:
  !data e n g u d. window (stream data) d.range (w2n g) u d.offset d.position /\ w2n n = d.range /\ d.range < 512 /\
      d.position + (55 - u) <= 8 * LENGTH data ==>
    ?f. (!r. y_cabac_2eEngine_2eresume_5fresidual_5fwindow_exec_runs e n g (n2w u) r <=> r = f) /\
        engine_has data f d.position d (MIN 32 (55 - u))
Proof
  rpt strip_tac >> `w2n g < d.range * 2 ** 55 /\ u <= 55` by full_simp_tac bool_ss [window_def] >>
  `55n < 2 ** 63 /\ 55n < 64 /\ 23n < 64 /\ 32n < 2 ** 63 /\ 55 - u < 2 ** 63` by (simp_tac std_ss [] >> decide_tac) >>
  `MIN 32 (55 - u) <= 32 /\ MIN 32 (55 - u) + u <= 55` by (rewrite_tac [MIN_DEF] >> COND_CASES_TAC >> decide_tac) >>
  qexists_tac `y_cabac_2eEngine_mk n ((w2w n << 55 - 1w - g) >>> 23) (n2w (MIN 32 (55 - u)))` >> conj_tac
  >- run_tac (rule "y_cabac_2eEngine_2eresume_5fresidual_5fwindow") [widen, shift_left, shift_right, sub_wraps,
       CabacEngineRefillTheory.int_sub, min_runs, engine_fields, ygx_result_11] >>
  drule_all left_word >> strip_tac >> drule_all window_leave >> strip_tac >>
  asm_rewrite_tac [engine_has_def, engine_fields] >>
  qpat_x_assum `d.position + _ <= _` mp_tac >> qpat_x_assum `MIN _ _ + u <= 55` mp_tac >> qpat_x_assum `u <= 55` mp_tac >>
  rpt (pop_assum kall_tac) >> decide_tac
QED
Theorem finish_decodes:
  !data w e u p d. y_avc_5fcabac_5fscan_2eResidualWindow_field_active w /\ window_has data w d u /\ valid_decoder d /\
      p + u = d.position /\ LENGTH data < 2 ** 60 ==>
    ?v f. (!r. y_avc_5fcabac_5fscan_2eResidualWindow_2efinish_exec_runs w e (n2w p) r <=> r = (v, f, n2w d.position)) /\
          ~y_avc_5fcabac_5fscan_2eResidualWindow_field_active v /\ engine_reads data f d.position d
Proof
  rewrite_tac [window_has_def, window_reads_def, valid_decoder_def] >> rpt strip_tac >>
  drule_all resume_decodes >> disch_then (qspec_then `e` strip_assume_tac) >>
  `d.position < 2 ** 63` by (full_simp_tac std_ss [] >> decide_tac) >>
  map_every qexists_tac [`y_avc_5fcabac_5fscan_2eResidualWindow_mk F (y_avc_5fcabac_5fscan_2eResidualWindow_field_range w)
    (y_avc_5fcabac_5fscan_2eResidualWindow_field_gap w) (n2w u)`, `f`] >>
  rewrite_tac [window_fields] >> conj_tac
  >- run_tac (rule "y_avc_5fcabac_5fscan_2eResidualWindow_2efinish") [ygx_bool_not_def, int_add, window_fields, ygx_result_11] >>
  rewrite_tac [engine_reads_def] >> qexists_tac `MIN 32 (55 - u)` >> first_assum ACCEPT_TAC
QED
Theorem finish_idle:
  !w e p. ~y_avc_5fcabac_5fscan_2eResidualWindow_field_active w ==>
    !r. y_avc_5fcabac_5fscan_2eResidualWindow_2efinish_exec_runs w e p r <=> r = (w, e, p)
Proof
  rpt gen_tac >> strip_tac >>
  run_tac (rule "y_avc_5fcabac_5fscan_2eResidualWindow_2efinish") [ygx_bool_not_def, ygx_result_11]
QED
val _ = export_theory();
