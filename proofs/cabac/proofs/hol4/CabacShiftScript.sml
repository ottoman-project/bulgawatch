open HolKernel Parse boolLib bossLib arithmeticTheory listTheory pairTheory wordsTheory wordsLib integerTheory integer_wordTheory intLib;
open YugoTypesTheory YugoExportTheory YugoExecTheory YugoExecLibTheory;
open CabacSpecTheory CabacAlgTheory CabacStepTheory CabacStreamTheory CabacReferenceTheory CabacCacheTheory;
open CabacEngineRefillTheory CabacBypassTheory CabacReadTheory CabacStartTheory CabacIntervalTheory;
val _ = new_theory "CabacShift";
val _ = intLib.deprecate_int ();
val flip = rpt gen_tac >> rewrite_tac [FST, SND] >> MATCH_ACCEPT_TAC EQ_SYM_EQ;

Definition more_bits_def:
  more_bits bits d m = <| range := d.range; offset := d.offset * 2 ** m + bits_value bits d.position m; position := d.position + m |>
End
Theorem cached_shifts:
  !m bits v k off p. cached bits v (k + m) off p ==> cached bits (v * 2 ** m) k (off * 2 ** m + bits_value bits p m) (p + m)
Proof
  Induct >- simp [bits_value_def] >> rpt strip_tac >>
  `k + SUC m = SUC (k + m)` by decide_tac >> full_simp_tac bool_ss [] >> imp_res_tac cached_shift >>
  first_x_assum drule >> rewrite_tac [EXP, bits_value_first] >>
  `v * (2 * 2 ** m) = 2 * v * 2 ** m /\ p + SUC m = p + 1 + m /\
   off * (2 * 2 ** m) + (bit_at bits p * 2 ** m + bits_value bits (p + 1) m) =
     (2 * off + bit_at bits p) * 2 ** m + bits_value bits (p + 1) m` by
    (rewrite_tac [RIGHT_ADD_DISTRIB] >> `off * (2 * 2 ** m) = 2 * off * 2 ** m /\ v * (2 * 2 ** m) = 2 * v * 2 ** m` by
       simp_tac bool_ss [AC MULT_ASSOC MULT_COMM] >> asm_rewrite_tac [] >> decide_tac) >>
  asm_rewrite_tac []
QED
Theorem offset_wide:
  !bits v k off p m. cached bits v k off p /\ (off + 1) * 2 ** m <= 2 ** 31 ==> v * 2 ** m < 2 ** 63
Proof
  rpt strip_tac >> imp_res_tac cached_offset >> `v DIV 2 ** 32 < off + 1` by decide_tac >>
  `v < (off + 1) * 2 ** 32` by (pop_assum mp_tac >> simp_tac bool_ss [DIV_LT_X, two_positive]) >>
  `v * 2 ** m < (off + 1) * 2 ** 32 * 2 ** m` by asm_rewrite_tac [LT_MULT_RCANCEL, two_positive] >>
  `(off + 1) * 2 ** 32 * 2 ** m = (off + 1) * 2 ** m * 2 ** 32` by simp_tac bool_ss [AC MULT_ASSOC MULT_COMM] >>
  `(off + 1) * 2 ** m * 2 ** 32 <= 2 ** 31 * 2 ** 32` by asm_rewrite_tac [LE_MULT_RCANCEL] >>
  `2n ** 31 * 2 ** 32 = 2 ** 63` by simp_tac bool_ss [GSYM EXP_ADD, DECIDE ``31 + 32 = 63n``] >>
  metis_tac [LESS_LESS_EQ_TRANS]
QED
Theorem offset_room:
  !bits v k off p m. cached bits v k off p /\ (off + 1) * 2 ** m <= 512 ==> v * 2 ** m < 2 ** 63
Proof
  rpt strip_tac >> match_mp_tac offset_wide >> map_every qexists_tac [`bits`, `k`, `off`, `p`] >> asm_rewrite_tac [] >>
  match_mp_tac LESS_EQ_TRANS >> qexists_tac `512` >> asm_rewrite_tac [] >> simp_tac std_ss []
QED
Theorem shifted_word:
  !(w:word64) m. w2n w * 2 ** m < 2 ** 63 ==> w2n (w << m) = w2n w * 2 ** m
Proof
  rpt strip_tac >> match_mp_tac shifted_value >> match_mp_tac LESS_TRANS >> qexists_tac `2 ** 63` >> asm_rewrite_tac [] >> simp_tac std_ss []
QED
Theorem free_count:
  !k. k < 2 ** 63 ==> (ygx_cast T F F (n2w k : word64) : word64 ygx_result) = YgxOk (n2w k) /\
                      (ygx_cast T F F (n2w k : word64) : word32 ygx_result) = YgxOk (n2w k)
Proof
  rpt strip_tac >> asm_simp_tac bool_ss [ygx_cast_def, LET_THM, int_of, i2w_num]
QED
Theorem consume_wide:
  !data e p d k m. engine_has data e p d (k + m) /\ (d.offset + 1) * 2 ** m <= 2 ** 31 /\ LENGTH data < 2 ** 60 ==>
    ?e'. (!r. y_cabac_2eEngine_2econsume_5fcached_exec_runs e (n2w p) (n2w m) r <=> r = (e', n2w (p + m))) /\
         engine_has data e' (p + m) (more_bits (stream data) d m) k
Proof
  rewrite_tac [engine_has_def] >> rpt strip_tac >> imp_res_tac offset_wide >>
  `k + m <= 32` by full_simp_tac bool_ss [cached_def] >>
  `LENGTH data < 1152921504606846976` by (qpat_x_assum `LENGTH data < _` mp_tac >> simp_tac std_ss []) >>
  `k + m < 2 ** 63 /\ p < 2 ** 63 /\ m < 2 ** 63 /\ m <= k + m /\ m < 64 /\ k + m - m = k /\ p + m + k <= 8 * LENGTH data` by
    (qpat_x_assum `_ * _ <= _ ** _` kall_tac >> qpat_x_assum `_ * _ < _ ** _` kall_tac >> simp_tac std_ss [] >> decide_tac) >>
  qexists_tac `y_cabac_2eEngine_mk (y_cabac_2eEngine_field_range_5f e) (y_cabac_2eEngine_field_offset_5f e << m) (n2w k)` >>
  conj_tac
  >- (gen_tac >> asm_simp_tac bool_ss [DB.fetch "YugoExport" "y_cabac_2eEngine_2econsume_5fcached_exec_runs_eq", free_count, shift_left,
        free_sub, free_add, ygx_result_11, UNWIND_THM1, UNWIND_THM2, engine_fields] >> flip) >>
  rewrite_tac [engine_fields, more_bits_def] >> imp_res_tac shifted_word >> imp_res_tac cached_shifts >>
  asm_simp_tac (srw_ss()) []
QED
Theorem consume_many:
  !data e p d k m. engine_has data e p d (k + m) /\ (d.offset + 1) * 2 ** m <= 512 /\ LENGTH data < 2 ** 60 ==>
    ?e'. (!r. y_cabac_2eEngine_2econsume_5fcached_exec_runs e (n2w p) (n2w m) r <=> r = (e', n2w (p + m))) /\
         engine_has data e' (p + m) (more_bits (stream data) d m) k
Proof
  rpt strip_tac >> match_mp_tac consume_wide >> asm_rewrite_tac [] >>
  match_mp_tac LESS_EQ_TRANS >> qexists_tac `512` >> asm_rewrite_tac [] >> simp_tac std_ss []
QED
Theorem refill_short:
  !data e p d k m. engine_has data e p d k /\ k < m /\ m <= 25 /\ LENGTH data < 2 ** 60 ==>
    if p + m <= 8 * LENGTH data then
      ?f j. (!r. y_cabac_2eEngine_2erefill_exec_runs e data (n2w p) (n2w m) r <=> r = (T, f)) /\ engine_has data f p d (j + m)
    else !r. y_cabac_2eEngine_2erefill_exec_runs e data (n2w p) (n2w m) r <=> r = (F, e)
Proof
  rpt strip_tac >> `p <= 8 * LENGTH data` by (qpat_x_assum `engine_has _ _ _ _ _` mp_tac >> rewrite_tac [engine_has_def] >> strip_tac >> decide_tac) >>
  `m < 2 ** 63` by (simp_tac std_ss [] >> decide_tac) >> asm_simp_tac bool_ss [refill_runs, LET_THM] >>
  qabbrev_tac `n = MIN 4 (LENGTH data - p DIV 8)` >>
  `p DIV 8 * 8 + p MOD 8 = p /\ p MOD 8 < 8` by metis_tac [eighths] >>
  `n <= 4 /\ p DIV 8 + n <= LENGTH data /\ p MOD 8 <= 8 * n /\ (p + m <= 8 * LENGTH data <=> ~(8 * n - p MOD 8 < m)) /\
   p + (8 * n - p MOD 8) <= 8 * LENGTH data` by
    (qunabbrev_tac `n` >> rewrite_tac [MIN_DEF] >> COND_CASES_TAC >> decide_tac) >>
  Cases_on `8 * n - p MOD 8 < m` >> asm_rewrite_tac [] >>
  `?j. 8 * n - p MOD 8 = j + m` by (qexists_tac `8 * n - p MOD 8 - m` >> decide_tac) >>
  qexists_tac `filled e (top_bytes data (p DIV 8) n) (p MOD 8) (8 * n - p MOD 8)` >>
  qexists_tac `j` >> conj_tac >- asm_rewrite_tac [] >>
  qpat_x_assum `_ = j + m` (assume_tac o GSYM) >> asm_rewrite_tac [] >>
  qspecl_then [`data`, `p`, `n`, `e`] mp_tac filled_cached >> asm_rewrite_tac [] >>
  qpat_x_assum `engine_has _ _ _ _ _` mp_tac >> rewrite_tac [engine_has_def] >> strip_tac >>
  imp_res_tac cached_offset >> asm_rewrite_tac [] >> strip_tac >> asm_rewrite_tac [filled_def, engine_fields]
QED
Theorem shift_many:
  !data e p d m. engine_reads data e p d /\ m <= 7 /\ (d.offset + 1) * 2 ** m <= 512 /\ LENGTH data < 2 ** 60 ==>
    if p + m <= 8 * LENGTH data then
      ?e'. (!r. y_cabac_2eEngine_2eshift_exec_runs e data (n2w p) (n2w m) r <=>
                r = (y_Result_3c_28_29_2c_20i32_3e_c0 y_tuple_28_29_mk, e', n2w (p + m))) /\
           engine_reads data e' (p + m) (more_bits (stream data) d m)
    else !r. y_cabac_2eEngine_2eshift_exec_runs e data (n2w p) (n2w m) r <=>
             r = (y_Result_3c_28_29_2c_20i32_3e_c1 0xFFFFFFEAw, e, n2w p)
Proof
  rpt strip_tac >> qpat_x_assum `engine_reads _ _ _ _` mp_tac >> CONV_TAC (LAND_CONV (REWRITE_CONV [engine_reads_def])) >> strip_tac >>
  `y_cabac_2eEngine_field_available_5f e = n2w k /\ k <= 32 /\ p + k <= 8 * LENGTH data` by
    (qpat_x_assum `engine_has _ _ _ _ _` mp_tac >> rewrite_tac [engine_has_def, cached_def] >> strip_tac >> asm_rewrite_tac []) >>
  `k < 2 ** 63 /\ m < 2 ** 63` by (qpat_x_assum `_ * _ <= 512` kall_tac >> simp_tac std_ss [] >> decide_tac) >>
  asm_simp_tac bool_ss [DB.fetch "YugoExport" "y_cabac_2eEngine_2eshift_exec_runs_eq", compares] >>
  Cases_on `k < m`
  >- (qspecl_then [`data`, `e`, `p`, `d`, `k`, `m`] mp_tac refill_short >>
      `m <= 25` by (qpat_x_assum `_ * _ <= 512` kall_tac >> decide_tac) >> asm_rewrite_tac [] >>
      Cases_on `p + m <= 8 * LENGTH data` >> asm_rewrite_tac [] >> strip_tac
      >- (qspecl_then [`data`, `f`, `p`, `d`, `j`, `m`] mp_tac consume_many >> asm_rewrite_tac [] >> strip_tac >>
          qexists_tac `e'` >> asm_simp_tac bool_ss [ygx_bool_not_def, ygx_result_11, FST, SND, UNWIND_THM1, UNWIND_THM2] >>
          conj_tac >- flip >> rewrite_tac [engine_reads_def] >> qexists_tac `j` >> first_assum ACCEPT_TAC) >>
      asm_simp_tac bool_ss [ygx_bool_not_def, ygx_result_11, FST, SND, UNWIND_THM1, UNWIND_THM2] >> flip) >>
  `p + m <= 8 * LENGTH data /\ k - m + m = k` by (qpat_x_assum `_ * _ <= 512` kall_tac >> decide_tac) >>
  qspecl_then [`data`, `e`, `p`, `d`, `k - m`, `m`] mp_tac consume_many >> asm_rewrite_tac [] >> strip_tac >> qexists_tac `e'` >>
  asm_simp_tac bool_ss [ygx_result_11, FST, SND, UNWIND_THM1, UNWIND_THM2] >>
  conj_tac >- flip >> rewrite_tac [engine_reads_def] >> qexists_tac `k - m` >> first_assum ACCEPT_TAC
QED
val _ = export_theory();
