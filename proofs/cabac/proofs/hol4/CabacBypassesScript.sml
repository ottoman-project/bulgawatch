open HolKernel Parse boolLib bossLib arithmeticTheory listTheory pairTheory wordsTheory wordsLib integerTheory integer_wordTheory intLib;
open YugoTypesTheory YugoExportTheory YugoExecTheory YugoExecLibTheory;
open CabacSpecTheory CabacBypassSpecTheory CabacBinsSpecTheory CabacQuotientTheory CabacAlgTheory CabacStepTheory CabacStreamTheory CabacReferenceTheory CabacCacheTheory;
open CabacEngineRefillTheory CabacBypassTheory CabacReadTheory CabacStartTheory CabacShiftTheory CabacChooseTheory CabacDecisionTheory CabacCachedTheory CabacFlagsTheory CabacRunLib;
val _ = new_theory "CabacBypasses";
val _ = intLib.deprecate_int ();
val flip = rpt gen_tac >> rewrite_tac [FST, SND] >> MATCH_ACCEPT_TAC EQ_SYM_EQ;

Theorem bins_so_far:
  !bits d n. d.offset < d.range ==>
    FST (decode_bypasses bits d n) < 2 ** n /\ (SND (decode_bypasses bits d n)).position = d.position + n /\
    (SND (decode_bypasses bits d n)).range = d.range /\ (SND (decode_bypasses bits d n)).offset < d.range
Proof
  rpt gen_tac >> strip_tac >> imp_res_tac bypasses_divide >> asm_rewrite_tac [FST, SND] >> `0 < d.range` by decide_tac >>
  asm_simp_tac (srw_ss()) [DIV_LT_X] >> qspecl_then [`d.offset`, `d.range`, `n`, `bits`, `d.position`] mp_tac bits_scaled >>
  asm_rewrite_tac [] >> simp_tac bool_ss [MULT_COMM]
QED
Theorem next_bin:
  !bits d n. FST (decode_bypasses bits d (SUC n)) = 2 * FST (decode_bypasses bits d n) + FST (decode_bypass bits (SND (decode_bypasses bits d n))) /\
             SND (decode_bypasses bits d (SUC n)) = SND (decode_bypass bits (SND (decode_bypasses bits d n)))
Proof
  rpt gen_tac >> rewrite_tac [decode_bypasses_def, LET_THM] >> CONV_TAC (DEPTH_CONV pairLib.GEN_BETA_CONV) >> rewrite_tac [FST, SND]
QED
val loop_rule = DB.fetch "YugoExport" "y_cabac_2eEngine_2ebypass_5fbits_exec_loop_1_eq";
val loop_steps = [compares, int_mul, int_add, CONJUNCT2 (CONJUNCT2 pair_value), ygx_result_11, FST, SND, TypeBase.case_def_of ``:y_Result_3ci64_2c_20i32_3e``,
  TypeBase.case_def_of ``:y_tuple_28i64_3b_29``, TypeBase.case_def_of ``:y_tuple_28i32_3b_29``,
  DB.fetch "YugoTypes" "y_tuple_28i32_3b_29_field_0_def", DB.fetch "YugoTypes" "y_tuple_28i32_3b_29_f0_def",
  DB.fetch "YugoTypes" "y_tuple_28i64_3b_29_field_0_def", DB.fetch "YugoTypes" "y_tuple_28i64_3b_29_f0_def"];
Theorem bypass_loop:
  !m i d n e data.
    i + m = n /\ n < 64 /\ d.offset < d.range /\ d.range < 512 /\ LENGTH data < 2 ** 60 /\
    engine_reads data e (d.position + i) (SND (decode_bypasses (stream data) d i)) ==>
    if d.position + n <= 8 * LENGTH data then
      ?e'. (!r. y_cabac_2eEngine_2ebypass_5fbits_exec_loop_1 (n2w i) (n2w n) data (n2w (d.position + i)) e
                  (n2w (FST (decode_bypasses (stream data) d i))) r <=>
                r = (y_Result_3ci64_2c_20i32_3e_c0 (n2w (FST (decode_bypasses (stream data) d n))), e', n2w (d.position + n))) /\
           engine_reads data e' (d.position + n) (SND (decode_bypasses (stream data) d n))
    else ?e'. !r. y_cabac_2eEngine_2ebypass_5fbits_exec_loop_1 (n2w i) (n2w n) data (n2w (d.position + i)) e
                    (n2w (FST (decode_bypasses (stream data) d i))) r <=>
                  r = (y_Result_3ci64_2c_20i32_3e_c1 0xFFFFFFEAw, e', n2w (8 * LENGTH data))
Proof
  Induct >> rpt strip_tac >> imp_res_tac engine_range >> `i < 2 ** 63 /\ n < 2 ** 63` by (simp_tac std_ss [] >> decide_tac)
  >- (`i = n` by decide_tac >> pop_assum SUBST_ALL_TAC >> asm_rewrite_tac [] >> qexists_tac `e` >> asm_rewrite_tac [] >>
      run_tac loop_rule [compares, prim_recTheory.LESS_REFL, ygx_result_11]) >>
  `i < n /\ i <= 62 /\ SUC i + m = n` by decide_tac >>
  qspecl_then [`stream data`, `d`, `i`] mp_tac bins_so_far >> asm_rewrite_tac [] >> strip_tac >>
  qspecl_then [`stream data`, `d`, `SUC i`] mp_tac bins_so_far >> asm_rewrite_tac [] >> strip_tac >>
  qspecl_then [`stream data`, `d`, `i`] mp_tac next_bin >> strip_tac >>
  qabbrev_tac `v = FST (decode_bypasses (stream data) d i)` >> qabbrev_tac `g = SND (decode_bypasses (stream data) d i)` >>
  qspecl_then [`data`, `e`, `d.position + i`, `g`] mp_tac bypass_decodes >> asm_rewrite_tac [] >>
  `2 ** SUC i <= 2 ** 63` by (asm_simp_tac bool_ss [EXP_BASE_LE_MONO, DECIDE ``1 < 2n``] >> decide_tac) >>
  `2 * v + FST (decode_bypass (stream data) g) < 2 ** 63` by (match_mp_tac LESS_LESS_EQ_TRANS >> qexists_tac `2 ** SUC i` >> metis_tac []) >>
  qabbrev_tac `b = FST (decode_bypass (stream data) g)` >>
  `v < 2 ** 63 /\ b < 2 ** 63 /\ 2 * v < 2 ** 63 /\ 2n < 2 ** 63 /\ i + 1 < 2 ** 63` by (qpat_x_assum `2 * v + b < _` mp_tac >>
    qpat_x_assum `i <= 62` mp_tac >> rpt (pop_assum kall_tac) >> simp_tac std_ss [] >> decide_tac) >>
  Cases_on `d.position + i < 8 * LENGTH data` >> asm_rewrite_tac [] >> strip_tac
  >- (first_x_assum (qspecl_then [`SUC i`, `d`, `n`, `e'`, `data`] mp_tac) >>
      asm_rewrite_tac [] >> rewrite_tac [ADD1, ADD_ASSOC] >> asm_rewrite_tac [] >> COND_CASES_TAC >> asm_rewrite_tac [] >>
      disch_then (qx_choose_then `f` strip_assume_tac) >> qexists_tac `f` >> asm_rewrite_tac [] >> run_tac loop_rule loop_steps) >>
  `d.position + i = 8 * LENGTH data /\ ~(d.position + n <= 8 * LENGTH data)` by
    (qpat_x_assum `d.position + i <= _` mp_tac >> qpat_x_assum `~(d.position + i < _)` mp_tac >> qpat_x_assum `i < n` mp_tac >>
     rpt (pop_assum kall_tac) >> decide_tac) >>
  asm_rewrite_tac [] >> qpat_x_assum `d.position + i = _` SUBST_ALL_TAC >> qexists_tac `e` >> run_tac loop_rule loop_steps
QED
Theorem narrow:
  !w:word64 t. w2n w DIV 2 ** 32 = t /\ t < 2 ** 32 ==>
    ygx_shift T F F w (32w : word64) = YgxOk (w >>> 32) /\ (ygx_cast F F F (w >>> 32) : word32 ygx_result) = YgxOk (n2w t) /\
    w2n (n2w t : word32) = t
Proof
  rpt gen_tac >> strip_tac >> `w2n (w >>> 32) = t` by asm_rewrite_tac [w2n_lsr] >> rpt conj_tac
  >- simp_tac (srw_ss()) [ygx_shift_def, ygx_value_def, LET_THM]
  >- asm_simp_tac bool_ss [ygx_cast_unsigned_ok]
  >> rewrite_tac [w2n_n2w, dimword_32] >> match_mp_tac LESS_MOD >> full_simp_tac std_ss []
QED
Theorem quotient_words:
  !t r (w:word32). w2n w = r /\ 0 < r /\ t < 2 ** 32 ==>
    ygx_divrem F F (n2w t : word32) w = YgxOk (n2w (t DIV r)) /\
    ygx_mul F T (n2w (t DIV r) : word32) w = YgxOk (n2w (t DIV r * r)) /\
    (ygx_cast F F T (n2w (t DIV r * r) : word32) : word64 ygx_result) = YgxOk (n2w (t DIV r * r)) /\
    (ygx_cast F T T (n2w (t DIV r) : word32) : word64 ygx_result) = YgxOk (n2w (t DIV r))
Proof
  rpt gen_tac >> strip_tac >>
  `t DIV r * r <= t /\ t DIV r <= t` by
    (conj_tac >- (mp_tac (Q.SPECL [`r`] DIVISION) >> asm_rewrite_tac [] >> disch_then (qspec_then `t` strip_assume_tac) >> decide_tac) >>
     match_mp_tac DIV_LESS_EQ >> asm_rewrite_tac []) >>
  `!x. x <= t ==> w2n (n2w x : word32) = x` by
    (rpt strip_tac >> rewrite_tac [w2n_n2w, dimword_32] >> match_mp_tac LESS_MOD >> full_simp_tac std_ss [] >> decide_tac) >>
  `w2n (n2w t : word32) = t` by (first_x_assum match_mp_tac >> rewrite_tac [LESS_EQ_REFL]) >>
  `w2n (n2w (t DIV r) : word32) = t DIV r /\ w2n (n2w (t DIV r * r) : word32) = t DIV r * r` by metis_tac [] >>
  `r <> 0 /\ t DIV r * r < dimword (:32)` by (rewrite_tac [dimword_32] >> full_simp_tac std_ss [] >> decide_tac) >>
  asm_simp_tac bool_ss [ygx_divrem_unsigned_ok, word_wide, widen, w2w_def] >>
  `w2n (n2w (t DIV r) : word32) * w2n w < dimword (:32)` by asm_rewrite_tac [] >>
  asm_simp_tac bool_ss [ygx_mul_unsigned_ok, word_mul_def]
QED
Theorem high_part:
  !b. b < 2 ** 32 ==> w2n ((n2w b : word64) << 32) = b * 2 ** 32
Proof
  rpt strip_tac >> `(n2w b : word64) << 32 = n2w (2 ** 32 * b)` by rewrite_tac [GSYM word_mul_n2w, WORD_MUL_LSL] >>
  pop_assum SUBST1_TAC >> `4294967296 * b < 18446744073709551616` by (full_simp_tac std_ss [] >> decide_tac) >>
  full_simp_tac std_ss [w2n_n2w, dimword_64] >> decide_tac
QED
Theorem divided_bins:
  !data g p d j n t.
    engine_has data g p d (j + n) /\ d.offset < d.range /\ d.range < 512 /\ n <= 16 /\ LENGTH data < 2 ** 60 /\
    d.offset * 2 ** n + bits_value (stream data) d.position n = t ==>
    ?h m. (!r. y_cabac_2eEngine_2econsume_5fcached_exec_runs g (n2w p) (n2w n) r <=> r = (h, n2w (p + n))) /\
      ygx_shift T F F (y_cabac_2eEngine_field_offset_5f h) (32w : word64) = YgxOk m /\ (ygx_cast F F F m : word32 ygx_result) = YgxOk (n2w t) /\
      w2n (y_cabac_2eEngine_field_range_5f h) = d.range /\ t < 2 ** 32 /\
      engine_reads data (y_cabac_2eEngine_mk (y_cabac_2eEngine_field_range_5f h)
        (y_cabac_2eEngine_field_offset_5f h - n2w (t DIV d.range * d.range) << 32) (y_cabac_2eEngine_field_available_5f h)) (p + n)
        (SND (decode_bypasses (stream data) d n))
Proof
  rpt strip_tac >>
  `(d.offset + 1) * 2 ** n <= 2 ** 25 /\ t < 2 ** 25` by
    (`2 ** n <= 2 ** 16` by asm_simp_tac bool_ss [EXP_BASE_LE_MONO, DECIDE ``1 < 2n``] >>
     `(d.offset + 1) * 2 ** n <= 512 * 2 ** 16` by (match_mp_tac LESS_MONO_MULT2 >> asm_rewrite_tac [] >> decide_tac) >>
     mp_tac (Q.SPECL [`n`, `stream data`, `d.position`] bits_value_bound) >> qpat_x_assum `_ = t` (assume_tac o GSYM) >> asm_rewrite_tac [] >>
     qpat_x_assum `_ <= 512 * _` mp_tac >> rewrite_tac [RIGHT_ADD_DISTRIB, MULT_CLAUSES] >> rpt (pop_assum kall_tac) >>
     simp_tac std_ss [] >> decide_tac) >>
  `(d.offset + 1) * 2 ** n <= 2 ** 31 /\ t < 2 ** 32` by
    (qpat_x_assum `_ <= 2 ** 25` mp_tac >> qpat_x_assum `t < _` mp_tac >> rpt (pop_assum kall_tac) >> simp_tac std_ss [] >> decide_tac) >>
  qspecl_then [`data`, `g`, `p`, `d`, `j`, `n`] mp_tac consume_wide >> asm_rewrite_tac [] >>
  disch_then (qx_choose_then `h` strip_assume_tac) >> qexists_tac `h` >> asm_rewrite_tac [] >>
  `(more_bits (stream data) d n).offset = t /\ (more_bits (stream data) d n).range = d.range /\
   (more_bits (stream data) d n).position = d.position + n` by (qpat_x_assum `_ = t` (assume_tac o GSYM) >> asm_simp_tac (srw_ss()) [more_bits_def]) >>
  `w2n (y_cabac_2eEngine_field_range_5f h) = d.range /\ w2n (y_cabac_2eEngine_field_offset_5f h) DIV 2 ** 32 = t` by
    (qpat_x_assum `engine_has _ h _ _ _` mp_tac >> rewrite_tac [engine_has_def] >> strip_tac >> imp_res_tac cached_offset >> asm_rewrite_tac []) >>
  drule_all narrow >> strip_tac >> qexists_tac `y_cabac_2eEngine_field_offset_5f h >>> 32` >> asm_rewrite_tac [] >>
  `0 < d.range` by decide_tac >>
  `t DIV d.range * d.range <= t /\ t - t DIV d.range * d.range = t MOD d.range` by
    (mp_tac (Q.SPECL [`d.range`] DIVISION) >> asm_rewrite_tac [] >> disch_then (qspec_then `t` strip_assume_tac) >> decide_tac) >>
  `t DIV d.range * d.range < 2 ** 32` by metis_tac [LESS_EQ_LESS_TRANS] >> drule high_part >> strip_tac >>
  `engine_reads data h (p + n) (more_bits (stream data) d n)` by metis_tac [has_reads] >>
  qspecl_then [`data`, `h`, `p + n`, `more_bits (stream data) d n`, `t DIV d.range * d.range`, `n2w (t DIV d.range * d.range) << 32`,
    `y_cabac_2eEngine_field_range_5f h`, `d.range`] mp_tac engine_less >> asm_rewrite_tac [] >>
  drule bypasses_divide >> disch_then (qspecl_then [`n`, `stream data`] SUBST1_TAC) >> asm_rewrite_tac [SND]
QED
Theorem int_tests:
  !a b. a < 2 ** 63 /\ b < 2 ** 63 ==>
    (ygx_value T (n2w a : word64) = ygx_value T (n2w b : word64) <=> a = b) /\
    (ygx_value T (n2w a : word64) <= ygx_value T (n2w b : word64) <=> a <= b)
Proof
  rpt gen_tac >> strip_tac >> asm_simp_tac bool_ss [int_of, INT_INJ, INT_LE]
QED
val bits_rule = DB.fetch "YugoExport" "y_cabac_2eEngine_2ebypass_5fbits_exec_runs_eq";
val bits_steps = [int_tests, enough, wide_shift, sub_wraps, ygx_result_11, FST, SND, engine_fields];
Theorem bypass_bits_decode:
  !data e p d n v d1.
    engine_reads data e p d /\ d.offset < d.range /\ d.range < 512 /\ n < 64 /\ LENGTH data < 2 ** 60 /\
    decode_bypasses (stream data) d n = (v, d1) ==>
    if p + n <= 8 * LENGTH data then
      ?e'. (!r. y_cabac_2eEngine_2ebypass_5fbits_exec_runs e data (n2w p) (n2w n) r <=>
                r = (y_Result_3ci64_2c_20i32_3e_c0 (n2w v), e', n2w (p + n))) /\ engine_reads data e' (p + n) d1
    else ?e'. !r. y_cabac_2eEngine_2ebypass_5fbits_exec_runs e data (n2w p) (n2w n) r <=>
                  r = (y_Result_3ci64_2c_20i32_3e_c1 0xFFFFFFEAw, e', n2w (8 * LENGTH data))
Proof
  rpt strip_tac >> imp_res_tac engine_position >> qpat_x_assum `d.position = p` (SUBST_ALL_TAC o GSYM) >>
  `v = FST (decode_bypasses (stream data) d n) /\ d1 = SND (decode_bypasses (stream data) d n)` by asm_rewrite_tac [FST, SND] >>
  qpat_x_assum `decode_bypasses _ _ _ = _` kall_tac >> asm_rewrite_tac [] >>
  `n < 2 ** 63 /\ 1n < 2 ** 63 /\ 2n < 2 ** 63 /\ 16n < 2 ** 63` by
    (qpat_x_assum `n < 64` mp_tac >> rpt (pop_assum kall_tac) >> simp_tac std_ss [] >> decide_tac) >>
  `?k. engine_has data e d.position d k` by metis_tac [engine_reads_def] >> drule has_reads >> strip_tac >>
  `k < 2 ** 63` by (qpat_x_assum `k <= 32` mp_tac >> rpt (pop_assum kall_tac) >> simp_tac std_ss [] >> decide_tac) >>
  qspecl_then [`n`, `0`, `d`, `n`, `e`, `data`] mp_tac bypass_loop >> asm_rewrite_tac [ADD_CLAUSES, decode_bypasses_def, FST, SND] >> strip_tac >>
  Cases_on `n = 1`
  >- (qpat_x_assum `n = 1` SUBST_ALL_TAC >> qpat_x_assum `if _ then _ else _` kall_tac >>
      qspecl_then [`data`, `e`, `d.position`, `d`] mp_tac bypass_decodes >> asm_rewrite_tac [] >>
      `decode_bypasses (stream data) d 1 = decode_bypass (stream data) d` by
        (rewrite_tac [ONE, decode_bypasses_def, LET_THM] >> CONV_TAC (DEPTH_CONV pairLib.GEN_BETA_CONV) >> rewrite_tac [FST, SND, MULT_CLAUSES, ADD_CLAUSES, PAIR]) >>
      `d.position + 1 <= 8 * LENGTH data <=> d.position < 8 * LENGTH data` by (rpt (pop_assum kall_tac) >> decide_tac) >> asm_rewrite_tac [] >>
      COND_CASES_TAC >> asm_rewrite_tac [] >> strip_tac
      >- (qexists_tac `e'` >> asm_rewrite_tac [] >> run_tac bits_rule bits_steps) >>
      `d.position = 8 * LENGTH data` by
        (qpat_x_assum `d.position + k <= _` mp_tac >> qpat_x_assum `~(d.position < _)` mp_tac >> rpt (pop_assum kall_tac) >> decide_tac) >> qpat_x_assum `d.position = _` SUBST_ALL_TAC >> qexists_tac `e` >> run_tac bits_rule bits_steps) >>
  Cases_on `2 <= n /\ n <= 16`
  >- (pop_assum strip_assume_tac >>
      `0 < d.range` by (qpat_x_assum `d.offset < _` mp_tac >> rpt (pop_assum kall_tac) >> decide_tac) >>
      `?t. d.offset * 2 ** n + bits_value (stream data) d.position n = t` by metis_tac [] >>
      `FST (decode_bypasses (stream data) d n) = t DIV d.range` by
        (qspecl_then [`n`, `stream data`, `d`] mp_tac bypasses_divide >> asm_rewrite_tac [] >> disch_then SUBST1_TAC >> rewrite_tac [FST]) >>
      Cases_on `n <= k`
      >- (`d.position + n <= 8 * LENGTH data /\ k - n + n = k` by
            (qpat_x_assum `d.position + k <= _` mp_tac >> qpat_x_assum `n <= k` mp_tac >> rpt (pop_assum kall_tac) >> decide_tac) >>
          qspecl_then [`data`, `e`, `d.position`, `d`, `k - n`, `n`, `t`] mp_tac divided_bins >> asm_rewrite_tac [] >> strip_tac >>
          qspecl_then [`t`, `d.range`, `y_cabac_2eEngine_field_range_5f h`] mp_tac quotient_words >> asm_rewrite_tac [] >> strip_tac >>
          qexists_tac `y_cabac_2eEngine_mk (y_cabac_2eEngine_field_range_5f h)
            (y_cabac_2eEngine_field_offset_5f h - n2w (t DIV d.range * d.range) << 32) (y_cabac_2eEngine_field_available_5f h)` >>
          asm_rewrite_tac [] >> run_tac bits_rule bits_steps) >>
      `k < n /\ n <= 25` by
        (qpat_x_assum `~(n <= k)` mp_tac >> qpat_x_assum `n <= 16` mp_tac >> rpt (pop_assum kall_tac) >> decide_tac) >>
      qspecl_then [`data`, `e`, `d.position`, `d`, `k`, `n`] mp_tac refill_short >> asm_rewrite_tac [] >>
      Cases_on `d.position + n <= 8 * LENGTH data` >> asm_rewrite_tac [] >> strip_tac
      >- (qspecl_then [`data`, `f`, `d.position`, `d`, `j`, `n`, `t`] mp_tac divided_bins >> asm_rewrite_tac [] >> strip_tac >>
          qspecl_then [`t`, `d.range`, `y_cabac_2eEngine_field_range_5f h`] mp_tac quotient_words >> asm_rewrite_tac [] >> strip_tac >>
          qexists_tac `y_cabac_2eEngine_mk (y_cabac_2eEngine_field_range_5f h)
            (y_cabac_2eEngine_field_offset_5f h - n2w (t DIV d.range * d.range) << 32) (y_cabac_2eEngine_field_available_5f h)` >>
          asm_rewrite_tac [] >> run_tac bits_rule bits_steps) >>
      qpat_x_assum `if _ then _ else _` mp_tac >> asm_rewrite_tac [] >> strip_tac >> qexists_tac `e'` >> run_tac bits_rule bits_steps) >>
  qpat_x_assum `if _ then _ else _` mp_tac >> COND_CASES_TAC >> asm_rewrite_tac [] >> strip_tac >> qexists_tac `e'` >> asm_rewrite_tac [] >>
  Cases_on `2 <= n` >> full_simp_tac bool_ss [] >> run_tac bits_rule bits_steps
QED
Theorem bypasses_valid:
  !bits d n. valid_decoder d ==> valid_decoder (SND (decode_bypasses bits d n))
Proof
  rewrite_tac [valid_decoder_def] >> rpt gen_tac >> strip_tac >>
  qspecl_then [`bits`, `d`, `n`] mp_tac bins_so_far >> asm_rewrite_tac [] >> strip_tac >> asm_rewrite_tac []
QED
val _ = export_theory();
