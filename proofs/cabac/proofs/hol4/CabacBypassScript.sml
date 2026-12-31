open HolKernel Parse boolLib bossLib arithmeticTheory listTheory wordsTheory wordsLib integerTheory integer_wordTheory intLib;
open YugoTypesTheory YugoExportTheory YugoExecTheory YugoExecLibTheory;
open pairTheory CabacSpecTheory CabacBypassSpecTheory CabacAlgTheory CabacStreamTheory CabacReferenceTheory CabacCacheTheory CabacEngineRefillTheory;
val _ = new_theory "CabacBypass";
val _ = intLib.deprecate_int ();

Definition engine_has_def:
  engine_has data e p d k <=>
    d.position = p /\ w2n (y_cabac_2eEngine_field_range_5f e) = d.range /\
    y_cabac_2eEngine_field_available_5f e = n2w k /\ p + k <= 8 * LENGTH data /\
    cached (stream data) (w2n (y_cabac_2eEngine_field_offset_5f e)) k d.offset p
End
Definition engine_reads_def:
  engine_reads data e p d <=> ?k. engine_has data e p d k
End
Definition one_bit_def:
  one_bit bits d = <| range := d.range; offset := 2 * d.offset + bit_at bits d.position; position := d.position + 1 |>
End
val flip = rpt gen_tac >> rewrite_tac [FST, SND] >> MATCH_ACCEPT_TAC EQ_SYM_EQ;
Theorem free_sub:
  !a b. b <= a /\ a < 2 ** 63 ==> ygx_sub T F (n2w a : word64) (n2w b) = YgxOk (n2w (a - b))
Proof
  rpt strip_tac >> `b < 2 ** 63` by decide_tac >>
  asm_simp_tac bool_ss [ygx_sub_def, int_of, ygx_checked_def, INT_SUB, i2w_num]
QED
Theorem free_add:
  !a b. a < 2 ** 63 /\ b < 2 ** 63 ==> ygx_add T F (n2w a : word64) (n2w b) = YgxOk (n2w (a + b))
Proof
  rpt strip_tac >> asm_simp_tac bool_ss [ygx_add_def, int_of, ygx_checked_def, INT_ADD, i2w_num]
QED
Theorem one_cast:
  (ygx_cast T F F (1w : word64) : word64 ygx_result) = YgxOk 1w
Proof
  EVAL_TAC
QED
Theorem offset_small:
  !bits v k off p. cached bits v k off p /\ off < 512 ==> v < 2 ** 63
Proof
  rpt strip_tac >> imp_res_tac cached_offset >> `v DIV 2 ** 32 < 512` by asm_rewrite_tac [] >>
  pop_assum mp_tac >> simp_tac std_ss [DIV_LT_X] >> decide_tac
QED
Theorem doubled:
  !w:word64. w2n w < 2 ** 63 ==> w2n (w << 1) = 2 * w2n w
Proof
  rpt strip_tac >> `w << 1 = n2w (2 * w2n w)` by
    (rewrite_tac [GSYM word_mul_n2w, n2w_w2n, WORD_MUL_LSL] >> simp_tac std_ss []) >>
  pop_assum SUBST1_TAC >> full_simp_tac std_ss [w2n_n2w, dimword_64] >> decide_tac
QED
Theorem consume_runs:
  !data e p d k. engine_has data e p d (SUC k) /\ d.offset < 512 /\ LENGTH data < 2 ** 60 ==>
    ?e'. (!r. y_cabac_2eEngine_2econsume_5fcached_exec_runs e (n2w p) 1w r <=> r = (e', n2w (p + 1))) /\
         engine_has data e' (p + 1) (one_bit (stream data) d) k
Proof
  rewrite_tac [engine_has_def] >> rpt strip_tac >> imp_res_tac offset_small >>
  `LENGTH data < 1152921504606846976` by (qpat_x_assum `LENGTH data < _` mp_tac >> simp_tac std_ss []) >>
  `SUC k < 2 ** 63 /\ p < 2 ** 63 /\ 1n < 2 ** 63 /\ 1 <= SUC k /\ 1n < 64 /\ SUC k - 1 = k` by (simp_tac std_ss [] >> decide_tac) >>
  qexists_tac `y_cabac_2eEngine_mk (y_cabac_2eEngine_field_range_5f e) (y_cabac_2eEngine_field_offset_5f e << 1) (n2w k)` >>
  conj_tac
  >- (gen_tac >> asm_simp_tac bool_ss [DB.fetch "YugoExport" "y_cabac_2eEngine_2econsume_5fcached_exec_runs_eq", one_cast, shift_left,
        free_sub, free_add, ygx_result_11, FST, SND, UNWIND_THM1, UNWIND_THM2, engine_fields] >> flip) >>
  rewrite_tac [engine_fields, one_bit_def] >> imp_res_tac doubled >> imp_res_tac cached_shift >>
  asm_simp_tac (srw_ss()) [] >> decide_tac
QED
Theorem engine_empty:
  !data e p d. engine_has data e p d 0 ==> y_cabac_2eEngine_field_available_5f e = n2w 0 /\ p <= 8 * LENGTH data
Proof
  rewrite_tac [engine_has_def, ADD_CLAUSES] >> rpt strip_tac >> asm_rewrite_tac []
QED
Theorem engine_some:
  !data e p d k. engine_has data e p d (SUC k) ==>
    y_cabac_2eEngine_field_available_5f e = n2w (SUC k) /\ p < 8 * LENGTH data /\ SUC k <= 32
Proof
  rewrite_tac [engine_has_def, cached_def] >> rpt strip_tac >> asm_rewrite_tac [] >> decide_tac
QED
Theorem refill_empty:
  !data e p d. engine_has data e p d 0 /\ p < 8 * LENGTH data /\ LENGTH data < 2 ** 60 ==>
    ?f j. (!r. y_cabac_2eEngine_2erefill_exec_runs e data (n2w p) 1w r <=> r = (T, f)) /\ engine_has data f p d (SUC j)
Proof
  rpt strip_tac >> `1n < 2 ** 63 /\ p <= 8 * LENGTH data` by (simp_tac std_ss [] >> decide_tac) >>
  asm_simp_tac bool_ss [refill_runs, LET_THM] >>
  qabbrev_tac `n = MIN 4 (LENGTH data - p DIV 8)` >>
  `p DIV 8 * 8 + p MOD 8 = p /\ p MOD 8 < 8` by metis_tac [eighths] >>
  `n <= 4 /\ p DIV 8 + n <= LENGTH data /\ p MOD 8 < 8 * n /\ p MOD 8 <= 8 * n` by
    (qunabbrev_tac `n` >> rewrite_tac [MIN_DEF] >> COND_CASES_TAC >> decide_tac) >>
  `~(8 * n - p MOD 8 < 1) /\ p + (8 * n - p MOD 8) <= 8 * LENGTH data` by decide_tac >>
  `?j. 8 * n - p MOD 8 = SUC j` by (qexists_tac `8 * n - p MOD 8 - 1` >> decide_tac) >>
  qexists_tac `filled e (top_bytes data (p DIV 8) n) (p MOD 8) (8 * n - p MOD 8)` >>
  qexists_tac `j` >> conj_tac >- asm_rewrite_tac [] >>
  qpat_x_assum `_ = SUC _` (assume_tac o GSYM) >> asm_rewrite_tac [] >>
  qspecl_then [`data`, `p`, `n`, `e`] mp_tac filled_cached >> asm_rewrite_tac [] >>
  qpat_x_assum `engine_has _ _ _ _ _` mp_tac >> rewrite_tac [engine_has_def] >> strip_tac >>
  imp_res_tac cached_offset >> asm_rewrite_tac [] >> strip_tac >> asm_rewrite_tac [filled_def, engine_fields]
QED
Theorem refill_over:
  !data e r. LENGTH data < 2 ** 60 ==>
    (y_cabac_2eEngine_2erefill_exec_runs e data (n2w (8 * LENGTH data)) 1w r <=> r = (F, e))
Proof
  rpt strip_tac >> `1n < 2 ** 63 /\ 8 * LENGTH data <= 8 * LENGTH data` by (simp_tac std_ss [] >> decide_tac) >>
  asm_simp_tac bool_ss [refill_runs, LET_THM] >>
  `(8 * LENGTH data) MOD 8 = 0 /\ (8 * LENGTH data) DIV 8 = LENGTH data` by
    (once_rewrite_tac [MULT_COMM] >> simp_tac bool_ss [MOD_EQ_0, MULT_DIV, DECIDE ``0 < 8n``]) >>
  asm_simp_tac bool_ss [SUB_EQUAL_0, MIN_0] >> simp_tac std_ss []
QED
Theorem shift_empty:
  !data e p d. engine_has data e p d 0 /\ d.offset < 512 /\ LENGTH data < 2 ** 60 ==>
    if p < 8 * LENGTH data then
      ?e'. (!r. y_cabac_2eEngine_2eshift_exec_runs e data (n2w p) 1w r <=>
                r = (y_Result_3c_28_29_2c_20i32_3e_c0 y_tuple_28_29_mk, e', n2w (p + 1))) /\
           engine_reads data e' (p + 1) (one_bit (stream data) d)
    else !r. y_cabac_2eEngine_2eshift_exec_runs e data (n2w p) 1w r <=> r = (y_Result_3c_28_29_2c_20i32_3e_c1 0xFFFFFFEAw, e, n2w p)
Proof
  rpt strip_tac >> imp_res_tac engine_empty >> `0n < 2 ** 63 /\ 1n < 2 ** 63` by simp_tac std_ss [] >>
  asm_simp_tac bool_ss [DB.fetch "YugoExport" "y_cabac_2eEngine_2eshift_exec_runs_eq", int_of, INT_LT, DECIDE ``0 < 1n``] >>
  Cases_on `p < 8 * LENGTH data`
  >- (qspecl_then [`data`, `e`, `p`, `d`] mp_tac refill_empty >> asm_rewrite_tac [] >> strip_tac >>
      qspecl_then [`data`, `f`, `p`, `d`, `j`] mp_tac consume_runs >> asm_rewrite_tac [] >> strip_tac >>
      qexists_tac `e'` >> asm_simp_tac bool_ss [ygx_bool_not_def, ygx_result_11, FST, SND, UNWIND_THM1, UNWIND_THM2] >>
      conj_tac >- flip >> rewrite_tac [engine_reads_def] >> qexists_tac `j` >> first_assum ACCEPT_TAC) >>
  `p = 8 * LENGTH data` by decide_tac >> pop_assum SUBST_ALL_TAC >>
  asm_simp_tac bool_ss [refill_over, UNWIND_THM1, UNWIND_THM2, ygx_bool_not_def, ygx_result_11, FST, SND, prim_recTheory.LESS_REFL] >> flip
QED
Theorem shift_runs:
  !data e p d. engine_reads data e p d /\ d.offset < 512 /\ LENGTH data < 2 ** 60 ==>
    if p < 8 * LENGTH data then
      ?e'. (!r. y_cabac_2eEngine_2eshift_exec_runs e data (n2w p) 1w r <=>
                r = (y_Result_3c_28_29_2c_20i32_3e_c0 y_tuple_28_29_mk, e', n2w (p + 1))) /\
           engine_reads data e' (p + 1) (one_bit (stream data) d)
    else !r. y_cabac_2eEngine_2eshift_exec_runs e data (n2w p) 1w r <=> r = (y_Result_3c_28_29_2c_20i32_3e_c1 0xFFFFFFEAw, e, n2w p)
Proof
  rpt strip_tac >> qpat_x_assum `engine_reads _ _ _ _` mp_tac >> CONV_TAC (LAND_CONV (REWRITE_CONV [engine_reads_def])) >>
  strip_tac >> Cases_on `k`
  >- (match_mp_tac shift_empty >> asm_rewrite_tac []) >>
  imp_res_tac engine_some >> `SUC n < 2 ** 63 /\ 1n < 2 ** 63 /\ ~(SUC n < 1)` by (simp_tac std_ss [] >> decide_tac) >>
  qspecl_then [`data`, `e`, `p`, `d`, `n`] mp_tac consume_runs >> asm_rewrite_tac [] >> strip_tac >> qexists_tac `e'` >>
  asm_simp_tac bool_ss [DB.fetch "YugoExport" "y_cabac_2eEngine_2eshift_exec_runs_eq", int_of, INT_LT, ygx_result_11, FST, SND, UNWIND_THM1, UNWIND_THM2] >>
  conj_tac >- flip >> rewrite_tac [engine_reads_def] >> qexists_tac `n` >> first_assum ACCEPT_TAC
QED
Theorem range_word:
  !w:word32. w2n w < 512 ==> w2n ((w2w w : word64) << 32) = w2n w * 2 ** 32
Proof
  rpt strip_tac >> `(w2w w : word64) << 32 = n2w (2 ** 32 * w2n w)` by rewrite_tac [GSYM word_mul_n2w, w2w_def, WORD_MUL_LSL] >>
  pop_assum SUBST1_TAC >> `4294967296 * w2n w < 18446744073709551616` by decide_tac >>
  full_simp_tac std_ss [w2n_n2w, dimword_64] >> decide_tac
QED
Theorem wide_shift:
  !a:word64. ygx_shift F F F a (32w : word64) = YgxOk (a << 32)
Proof
  gen_tac >> match_mp_tac shift_left >> simp_tac std_ss []
QED
Theorem word_less:
  !(a:'a word) b. ygx_value F a < ygx_value F b <=> w2n a < w2n b
Proof
  simp_tac bool_ss [ygx_value_def, INT_LT]
QED
Theorem word_geq:
  !(a:'a word) b. ygx_value F a >= ygx_value F b <=> ~(w2n a < w2n b)
Proof
  simp_tac bool_ss [ygx_value_def, int_ge, INT_LE, NOT_LESS]
QED
Theorem sub_value:
  !(a:'a word) b. w2n b <= w2n a ==> w2n (a - b) = w2n a - w2n b
Proof
  rpt strip_tac >> asm_simp_tac bool_ss [word_sub_w2n, WORD_LS]
QED
Theorem value_runs:
  !data e p d. engine_reads data e p d /\ d.range < 512 ==>
    ?e'. (!r. y_cabac_2eEngine_2ebypass_5fvalue_exec_runs e r <=> r = (if d.range <= d.offset then 1w else 0w, e')) /\
         engine_reads data e' p (if d.range <= d.offset then d with offset := d.offset - d.range else d)
Proof
  rewrite_tac [engine_reads_def] >> rpt strip_tac >>
  qpat_x_assum `engine_has _ _ _ _ _` mp_tac >> rewrite_tac [engine_has_def] >> strip_tac >>
  qabbrev_tac `v = y_cabac_2eEngine_field_offset_5f e` >> qabbrev_tac `w = y_cabac_2eEngine_field_range_5f e` >>
  `w2n w < 512` by asm_rewrite_tac [] >> imp_res_tac range_word >> imp_res_tac cached_compare >>
  asm_simp_tac bool_ss [DB.fetch "YugoExport" "y_cabac_2eEngine_2ebypass_5fvalue_exec_runs_eq", widen, wide_shift, word_less, sub_wraps,
    ygx_result_11, FST, SND, UNWIND_THM1, UNWIND_THM2] >>
  Cases_on `d.range <= d.offset`
  >- (`~(d.offset < d.range)` by decide_tac >> asm_rewrite_tac [] >>
      qexists_tac `y_cabac_2eEngine_mk w (v - w2w w << 32) (n2w k)` >> conj_tac >- flip >>
      qexists_tac `k` >> asm_rewrite_tac [engine_fields] >>
      `~(w2n v < d.range * 2 ** 32)` by asm_rewrite_tac [] >>
      `w2n ((w2w w : word64) << 32) <= w2n v` by (asm_rewrite_tac [] >> decide_tac) >> imp_res_tac sub_value >>
      imp_res_tac cached_sub >> asm_simp_tac (srw_ss()) [] >> full_simp_tac std_ss []) >>
  `d.offset < d.range` by decide_tac >> asm_rewrite_tac [] >> qexists_tac `e` >> conj_tac >- flip >>
  qexists_tac `k` >> map_every qunabbrev_tac [`v`, `w`] >> asm_rewrite_tac []
QED

Theorem one_bit_fields:
  !bits d. (one_bit bits d).range = d.range /\ (one_bit bits d).offset = 2 * d.offset + bit_at bits d.position /\
    (one_bit bits d).position = d.position + 1
Proof
  simp [one_bit_def]
QED
Theorem bypass_value:
  !bits d. decode_bypass bits d =
    (if d.range <= (one_bit bits d).offset then 1 else 0,
     if d.range <= (one_bit bits d).offset then one_bit bits d with offset := (one_bit bits d).offset - d.range else one_bit bits d)
Proof
  rpt gen_tac >> simp [decode_bypass_def, one_bit_def] >> COND_CASES_TAC >>
  simp [DB.fetch "CabacSpec" "decoder_component_equality"]
QED
Theorem engine_position:
  !data e p d. engine_reads data e p d ==> d.position = p
Proof
  simp [engine_reads_def, engine_has_def] >> metis_tac []
QED
Theorem bypass_decodes:
  !data e p d. engine_reads data e p d /\ d.offset < d.range /\ d.range < 512 /\ LENGTH data < 2 ** 60 ==>
    if p < 8 * LENGTH data then
      ?e'. (!r. y_cabac_2eEngine_2ebypass_exec_runs e data (n2w p) r <=>
                r = (y_Result_3ci64_2c_20i32_3e_c0 (n2w (FST (decode_bypass (stream data) d))), e', n2w (p + 1))) /\
           engine_reads data e' (p + 1) (SND (decode_bypass (stream data) d))
    else !r. y_cabac_2eEngine_2ebypass_exec_runs e data (n2w p) r <=> r = (y_Result_3ci64_2c_20i32_3e_c1 0xFFFFFFEAw, e, n2w p)
Proof
  rpt strip_tac >> `d.offset < 512` by decide_tac >> qspecl_then [`data`, `e`, `p`, `d`] mp_tac shift_runs >> asm_rewrite_tac [] >>
  `ygx_value F (1w : word32) <> ygx_value F (0w : word32)` by EVAL_TAC >>
  Cases_on `p < 8 * LENGTH data` >> asm_rewrite_tac [] >> strip_tac
  >- (qspecl_then [`data`, `e'`, `p + 1`, `one_bit (stream data) d`] mp_tac value_runs >> asm_rewrite_tac [one_bit_fields] >>
      disch_then (qx_choose_then `f` strip_assume_tac) >> qexists_tac `f` >>
      asm_simp_tac bool_ss [DB.fetch "YugoExport" "y_cabac_2eEngine_2ebypass_exec_runs_eq", ygx_result_11, FST, SND, UNWIND_THM1, UNWIND_THM2,
        TypeBase.case_def_of ``:y_Result_3c_28_29_2c_20i32_3e``] >>
      rewrite_tac [bypass_value, FST, SND, one_bit_fields] >>
      conj_tac >- (COND_CASES_TAC >> flip) >> first_assum ACCEPT_TAC) >>
  asm_simp_tac bool_ss [DB.fetch "YugoExport" "y_cabac_2eEngine_2ebypass_exec_runs_eq", ygx_result_11, FST, SND, UNWIND_THM1, UNWIND_THM2,
    TypeBase.case_def_of ``:y_Result_3c_28_29_2c_20i32_3e``, DB.fetch "YugoTypes" "y_tuple_28i32_3b_29_field_0_def",
    DB.fetch "YugoTypes" "y_tuple_28i32_3b_29_f0_def", TypeBase.case_def_of ``:y_tuple_28i32_3b_29``] >> flip
QED
Theorem bypass_keeps:
  !bits d. d.offset < d.range ==>
    (SND (decode_bypass bits d)).offset < (SND (decode_bypass bits d)).range /\ (SND (decode_bypass bits d)).range = d.range
Proof
  rpt gen_tac >> strip_tac >> mp_tac (SPEC_ALL (Q.SPECL [`bits`, `d.position`] bit_at_bound)) >>
  simp [decode_bypass_def] >> rw [] >> decide_tac
QED

Theorem renorm_none:
  !bits d. 256 <= d.range ==> renorm bits d = d
Proof
  rpt strip_tac >> once_rewrite_tac [renorm_def] >> `~(d.range < 256)` by decide_tac >> asm_rewrite_tac []
QED
Theorem renorm_one:
  !bits d. 128 <= d.range /\ d.range < 256 ==> renorm bits d = one_bit bits <| range := 2 * d.range; offset := d.offset; position := d.position |>
Proof
  rpt strip_tac >> once_rewrite_tac [renorm_def] >> `0 < d.range /\ 256 <= 2 * d.range` by decide_tac >> asm_rewrite_tac [] >>
  qmatch_goalsub_abbrev_tac `renorm bits f` >> `256 <= f.range` by simp [Abbr `f`] >>
  asm_simp_tac bool_ss [renorm_none] >> simp [Abbr `f`, one_bit_def]
QED
Theorem zeros_24:
  !w:word32. 128 <= w2n w /\ w2n w < 256 ==> ygx_leading_zeros w = 24
Proof
  rpt strip_tac >> `w <> 0w` by (strip_tac >> full_simp_tac std_ss [word_0_n2w]) >>
  `bit$LOG2 (w2n w) = 7` by (match_mp_tac bitTheory.LOG2_UNIQUE >> simp []) >>
  asm_simp_tac std_ss [ygx_leading_zeros_def, dimindex_32]
QED
Theorem one_step:
  ygx_sub T T (n2w 24 : word64) 23w = YgxOk 1w /\ (ygx_cast T F T (1w : word64) : word32 ygx_result) = YgxOk 1w
Proof
  EVAL_TAC
QED
Theorem engine_range:
  !data e p d. engine_reads data e p d ==> w2n (y_cabac_2eEngine_field_range_5f e) = d.range /\ p <= 8 * LENGTH data
Proof
  rewrite_tac [engine_reads_def, engine_has_def] >> rpt strip_tac >> asm_rewrite_tac [] >> decide_tac
QED
Theorem engine_compare:
  !data e p d. engine_reads data e p d ==> !r. w2n (y_cabac_2eEngine_field_offset_5f e) < r * 2 ** 32 <=> d.offset < r
Proof
  rewrite_tac [engine_reads_def, engine_has_def] >> rpt strip_tac >> imp_res_tac cached_compare >> asm_rewrite_tac []
QED
Theorem doubled_32:
  !w:word32. w2n w < 512 ==> w2n (w << 1) = 2 * w2n w
Proof
  rpt strip_tac >> rewrite_tac [lsl_value] >> `w2n w * 2 < 4294967296` by decide_tac >> asm_simp_tac std_ss [] >> decide_tac
QED
Theorem engine_ranged:
  !data e p d w r. engine_reads data e p d /\ w2n w = r ==>
    engine_reads data (y_cabac_2eEngine_mk w (y_cabac_2eEngine_field_offset_5f e) (y_cabac_2eEngine_field_available_5f e)) p
      <| range := r; offset := d.offset; position := d.position |>
Proof
  rewrite_tac [engine_reads_def, engine_has_def] >> rpt strip_tac >> qexists_tac `k` >> rewrite_tac [engine_fields] >> simp []
QED
Theorem renorm_small:
  !data e p d. engine_reads data e p d /\ d.offset < 512 /\ 128 <= d.range /\ d.range < 256 /\ LENGTH data < 2 ** 60 ==>
    if (renorm (stream data) d).position <= 8 * LENGTH data then
      ?e'. (!r. y_cabac_2eEngine_2erenorm_exec_runs e data (n2w p) r <=>
                r = (y_Result_3c_28_29_2c_20i32_3e_c0 y_tuple_28_29_mk, e', n2w (renorm (stream data) d).position)) /\
           engine_reads data e' (renorm (stream data) d).position (renorm (stream data) d)
    else ?e'. !r. y_cabac_2eEngine_2erenorm_exec_runs e data (n2w p) r <=> r = (y_Result_3c_28_29_2c_20i32_3e_c1 0xFFFFFFEAw, e', n2w p)
Proof
  rpt strip_tac >> imp_res_tac engine_position >> imp_res_tac engine_range >>
  `ygx_value F (1w : word32) <> ygx_value F (0w : word32) /\
   w2n (256w : word32) = 256` by EVAL_TAC >>
  qabbrev_tac `w = y_cabac_2eEngine_field_range_5f e` >> qabbrev_tac `g = <| range := 2 * d.range; offset := d.offset; position := d.position |>` >>
  `renorm (stream data) d = one_bit (stream data) g` by (qunabbrev_tac `g` >> match_mp_tac renorm_one >> asm_rewrite_tac []) >>
  `g.offset = d.offset /\ g.position = d.position /\ g.range = 2 * d.range` by simp [Abbr `g`] >>
  `ygx_leading_zeros w = 24` by (match_mp_tac zeros_24 >> asm_rewrite_tac []) >>
  qabbrev_tac `f = y_cabac_2eEngine_mk (w << 1) (y_cabac_2eEngine_field_offset_5f e) (y_cabac_2eEngine_field_available_5f e)` >>
  `engine_reads data f p g` by
    (qunabbrev_tac `f` >> qunabbrev_tac `g` >> match_mp_tac engine_ranged >>
     `w2n w < 512` by decide_tac >> imp_res_tac doubled_32 >> asm_rewrite_tac []) >>
  `g.offset < 512` by asm_rewrite_tac [] >>
  qspecl_then [`data`, `f`, `p`, `g`] mp_tac shift_runs >> asm_rewrite_tac [one_bit_fields] >>
  `p + 1 <= 8 * LENGTH data <=> p < 8 * LENGTH data` by decide_tac >> asm_rewrite_tac [] >>
  `ygx_shift F F F w (1w : word32) = YgxOk (w << 1)` by (match_mp_tac shift_32 >> decide_tac) >>
  Cases_on `p < 8 * LENGTH data` >> asm_rewrite_tac [] >> strip_tac
  >- (qexists_tac `e'` >> asm_rewrite_tac [] >>
      asm_simp_tac bool_ss [DB.fetch "YugoExport" "y_cabac_2eEngine_2erenorm_exec_runs_eq", word_less,
        DB.fetch "YugoExport" "y_core_2eleading_5fzeros_07b7845f60b2_exec_runs_eq", one_step, ygx_result_11, FST, SND, UNWIND_THM1,
        UNWIND_THM2, TypeBase.case_def_of ``:y_Result_3c_28_29_2c_20i32_3e``] >> flip) >>
  qexists_tac `f` >>
  asm_simp_tac bool_ss [DB.fetch "YugoExport" "y_cabac_2eEngine_2erenorm_exec_runs_eq", word_less,
    DB.fetch "YugoExport" "y_core_2eleading_5fzeros_07b7845f60b2_exec_runs_eq", one_step, ygx_result_11, FST, SND, UNWIND_THM1,
    UNWIND_THM2, TypeBase.case_def_of ``:y_Result_3c_28_29_2c_20i32_3e``, DB.fetch "YugoTypes" "y_tuple_28i32_3b_29_field_0_def",
    DB.fetch "YugoTypes" "y_tuple_28i32_3b_29_f0_def", TypeBase.case_def_of ``:y_tuple_28i32_3b_29``] >> flip
QED
Theorem renorm_runs:
  !data e p d. engine_reads data e p d /\ d.offset < 512 /\ 128 <= d.range /\ LENGTH data < 2 ** 60 ==>
    if (renorm (stream data) d).position <= 8 * LENGTH data then
      ?e'. (!r. y_cabac_2eEngine_2erenorm_exec_runs e data (n2w p) r <=>
                r = (y_Result_3c_28_29_2c_20i32_3e_c0 y_tuple_28_29_mk, e', n2w (renorm (stream data) d).position)) /\
           engine_reads data e' (renorm (stream data) d).position (renorm (stream data) d)
    else ?e'. !r. y_cabac_2eEngine_2erenorm_exec_runs e data (n2w p) r <=> r = (y_Result_3c_28_29_2c_20i32_3e_c1 0xFFFFFFEAw, e', n2w p)
Proof
  rpt strip_tac >> imp_res_tac engine_position >> imp_res_tac engine_range >>
  `ygx_value F (1w : word32) <> ygx_value F (0w : word32) /\
   w2n (256w : word32) = 256` by EVAL_TAC >>
  Cases_on `d.range < 256` >- (match_mp_tac renorm_small >> asm_rewrite_tac []) >>
  `renorm (stream data) d = d` by (match_mp_tac renorm_none >> decide_tac) >>
  asm_rewrite_tac [] >> qexists_tac `e` >>
  asm_simp_tac bool_ss [DB.fetch "YugoExport" "y_cabac_2eEngine_2erenorm_exec_runs_eq", word_less, ygx_result_11] >> flip
QED
Theorem terminate_decodes:
  !data e p d bin d'. engine_reads data e p d /\ d.offset < d.range /\ 256 <= d.range /\ d.range < 512 /\ LENGTH data < 2 ** 60 /\
    decode_terminate (stream data) d = (bin, d') ==>
    if d'.position <= 8 * LENGTH data then
      ?e'. (!r. y_cabac_2eEngine_2eterminate_exec_runs e data (n2w p) r <=>
                r = (y_Result_3cBool_2c_20i32_3e_c0 (bin = 1), e', n2w d'.position)) /\
           engine_reads data e' d'.position d'
    else ?e'. !r. y_cabac_2eEngine_2eterminate_exec_runs e data (n2w p) r <=> r = (y_Result_3cBool_2c_20i32_3e_c1 0xFFFFFFEAw, e', n2w p)
Proof
  rpt strip_tac >> imp_res_tac engine_position >> imp_res_tac engine_range >> first_assum (assume_tac o MATCH_MP engine_compare) >>
  `ygx_value F (1w : word32) <> ygx_value F (0w : word32)` by EVAL_TAC >>
  qabbrev_tac `w = y_cabac_2eEngine_field_range_5f e` >> qabbrev_tac `v = y_cabac_2eEngine_field_offset_5f e` >>
  `ygx_sub F T w 2w = YgxOk (w - 2w)` by
    (match_mp_tac ygx_sub_unsigned_ok >> simp []) >>
  `w2n (w - 2w) = d.range - 2` by
    (`w2n (2w : word32) = 2` by EVAL_TAC >> `w2n (2w : word32) <= w2n w` by decide_tac >> imp_res_tac sub_value >> decide_tac) >>
  qabbrev_tac `u = w - 2w` >> qabbrev_tac `f = y_cabac_2eEngine_mk u v (y_cabac_2eEngine_field_available_5f e)` >>
  qabbrev_tac `g = <| range := d.range - 2; offset := d.offset; position := d.position |>` >>
  `g.range = d.range - 2 /\ g.offset = d.offset /\ g.position = d.position` by simp [Abbr `g`] >>
  `engine_reads data f p g` by
    (qunabbrev_tac `f` >> qunabbrev_tac `g` >> qunabbrev_tac `v` >> match_mp_tac engine_ranged >> asm_rewrite_tac []) >>
  `w2n ((w2w u : word64) << 32) = (d.range - 2) * 2 ** 32` by
    (`w2n u < 512` by decide_tac >> imp_res_tac range_word >> asm_rewrite_tac []) >>
  `(bin, d') = if d.range - 2 <= d.offset then (1, g) else (0, renorm (stream data) g)` by
    (qpat_x_assum `decode_terminate _ _ = _` (rewrite_tac o single o GSYM) >> qunabbrev_tac `g` >> simp [decode_terminate_def]) >>
  `g.offset < 512 /\ 128 <= g.range` by
    (`d.offset < 512 /\ 128 <= d.range - 2` by (qpat_x_assum `!r. _` kall_tac >> decide_tac) >> asm_rewrite_tac []) >>
  asm_simp_tac bool_ss [DB.fetch "YugoExport" "y_cabac_2eEngine_2eterminate_exec_runs_eq", ygx_result_11, UNWIND_THM1, UNWIND_THM2,
    engine_fields, widen, wide_shift, word_geq] >>
  Cases_on `d.range - 2 <= d.offset`
  >- (`~(d.offset < d.range - 2)` by asm_rewrite_tac [NOT_LESS] >> `d' = g /\ bin = 1` by
        (qpat_x_assum `(bin, d') = _` mp_tac >> asm_rewrite_tac [PAIR_EQ] >> strip_tac >> asm_rewrite_tac []) >>
      asm_rewrite_tac [] >> qexists_tac `f` >> asm_rewrite_tac [] >> flip) >>
  `d.offset < d.range - 2` by (pop_assum mp_tac >> rewrite_tac [NOT_LESS_EQUAL]) >>
  qspecl_then [`data`, `f`, `p`, `g`] mp_tac renorm_runs >> asm_rewrite_tac [] >>
  `d' = renorm (stream data) g /\ bin = 0` by
    (qpat_x_assum `(bin, d') = _` mp_tac >> asm_rewrite_tac [PAIR_EQ] >> strip_tac >> asm_rewrite_tac []) >> asm_rewrite_tac [] >>
  COND_CASES_TAC >> asm_rewrite_tac [] >> strip_tac >> qexists_tac `e'` >>
  asm_simp_tac bool_ss [ygx_result_11, FST, SND, UNWIND_THM1, UNWIND_THM2, DECIDE ``0 <> 1n``,
    TypeBase.case_def_of ``:y_Result_3c_28_29_2c_20i32_3e``, DB.fetch "YugoTypes" "y_tuple_28i32_3b_29_field_0_def",
    DB.fetch "YugoTypes" "y_tuple_28i32_3b_29_f0_def", TypeBase.case_def_of ``:y_tuple_28i32_3b_29``] >> flip
QED
val _ = export_theory();
