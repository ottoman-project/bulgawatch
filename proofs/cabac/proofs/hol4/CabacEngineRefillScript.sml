open HolKernel Parse boolLib bossLib arithmeticTheory listTheory rich_listTheory wordsTheory wordsLib integerTheory integer_wordTheory intLib blastLib;
open YugoTypesTheory YugoExportTheory YugoExecTheory YugoExecLibTheory;
open CabacSpecTheory CabacAlgTheory CabacStreamTheory CabacReferenceTheory CabacCacheTheory;
val _ = new_theory "CabacEngineRefill";
val _ = intLib.deprecate_int ();

Theorem int_of:
  !n. n < 2 ** 63 ==> ygx_value T (n2w n : word64) = &n
Proof
  simp_tac bool_ss [ygx_value_def, small_int]
QED
Theorem fits_int:
  !n. n < 2 ** 63 ==> ygx_fits T 64 (&n)
Proof
  rpt strip_tac >> `!a b:num. -&a <= (&b : int)` by intLib.ARITH_TAC >>
  simp_tac bool_ss [ygx_fits_def, DECIDE ``64 - 1 = 63n``, INT_EXP] >> asm_rewrite_tac [INT_LT]
QED
Theorem fits_num:
  !m n. n < 2 ** m ==> ygx_fits F m (&n)
Proof
  rpt strip_tac >> asm_simp_tac bool_ss [ygx_fits_def, INT_EXP, INT_LT, INT_POS]
QED
Theorem int_sub:
  !a b. b <= a /\ a < 2 ** 63 ==> ygx_sub T T (n2w a : word64) (n2w b) = YgxOk (n2w (a - b))
Proof
  rpt strip_tac >> `b < 2 ** 63 /\ a - b < 2 ** 63` by decide_tac >>
  asm_simp_tac bool_ss [ygx_sub_def, int_of, ygx_checked_def, INT_SUB, i2w_num, fits_int, dimindex_64]
QED
Theorem int_add:
  !a b. a + b < 2 ** 63 ==> ygx_add T T (n2w a : word64) (n2w b) = YgxOk (n2w (a + b))
Proof
  rpt strip_tac >> `a < 2 ** 63 /\ b < 2 ** 63` by decide_tac >>
  asm_simp_tac bool_ss [ygx_add_def, int_of, ygx_checked_def, INT_ADD, i2w_num, fits_int, dimindex_64]
QED
Theorem int_mul:
  !a b. a < 2 ** 63 /\ b < 2 ** 63 /\ a * b < 2 ** 63 ==> ygx_mul T T (n2w a : word64) (n2w b) = YgxOk (n2w (a * b))
Proof
  rpt strip_tac >>
  asm_simp_tac bool_ss [ygx_mul_def, int_of, ygx_checked_def, INT_MUL, i2w_num, fits_int, dimindex_64]
QED
Theorem int_eighth:
  !a. a < 2 ** 63 ==> ygx_shift T T T (n2w a : word64) (3w : word64) = YgxOk (n2w (a DIV 8))
Proof
  rpt strip_tac >> `a < 18446744073709551616` by (full_simp_tac std_ss [] >> decide_tac) >>
  `~word_msb (n2w a : word64)` by asm_simp_tac std_ss [word_msb_n2w, dimindex_64, bitTheory.NOT_BIT_GT_TWOEXP] >>
  `(n2w a : word64) >> 3 = n2w a >>> 3` by (pop_assum mp_tac >> BBLAST_TAC) >>
  `(n2w a : word64) >>> 3 = n2w (a DIV 8)` by
    (rewrite_tac [GSYM w2n_11, w2n_lsr] >> asm_simp_tac std_ss [w2n_n2w, dimword_64] >>
     `a DIV 8 < 18446744073709551616` by (simp_tac std_ss [DIV_LT_X] >> decide_tac) >> asm_simp_tac std_ss []) >>
  asm_simp_tac std_ss [ygx_shift_def, int_of, dimindex_64, LET_THM, INT_LE, INT_LT, INT_POS, NUM_OF_INT]
QED
Theorem low_three:
  !a. (n2w a && 7w) : word64 = n2w (a MOD 8)
Proof
  gen_tac >> `7 = 2 ** 3 - 1n` by EVAL_TAC >> pop_assum SUBST1_TAC >> rewrite_tac [WORD_AND_EXP_SUB1] >> simp_tac std_ss []
QED
Theorem count_32:
  !k. k < 2 ** 32 ==> (ygx_cast T F T (n2w k : word64) : word32 ygx_result) = YgxOk (n2w k)
Proof
  rpt strip_tac >> `k < 2 ** 63` by (full_simp_tac std_ss [] >> decide_tac) >>
  asm_simp_tac bool_ss [ygx_cast_def, LET_THM, int_of, i2w_num, fits_num, dimindex_32]
QED
Theorem widen:
  !w:word32. (ygx_cast F F T w : word64 ygx_result) = YgxOk (w2w w)
Proof
  gen_tac >> assume_tac (REWRITE_RULE [dimword_32] (Q.SPEC `w` (INST_TYPE [``:'a`` |-> ``:32``] w2n_lt))) >>
  `w2n w < 2 ** 64` by (full_simp_tac std_ss [] >> decide_tac) >>
  asm_simp_tac bool_ss [ygx_cast_def, LET_THM, ygx_value_def, i2w_num, fits_num, dimindex_64, w2w_def]
QED
Theorem widen_byte:
  !w:word8. (ygx_cast F F T w : word32 ygx_result) = YgxOk (w2w w)
Proof
  gen_tac >> assume_tac (REWRITE_RULE [dimword_8] (Q.SPEC `w` (INST_TYPE [``:'a`` |-> ``:8``] w2n_lt))) >>
  `w2n w < 2 ** 32` by (full_simp_tac std_ss [] >> decide_tac) >>
  asm_simp_tac bool_ss [ygx_cast_def, LET_THM, ygx_value_def, i2w_num, fits_num, dimindex_32, w2w_def]
QED
Theorem shift_32:
  !(a:word32) k. k < 32 ==> ygx_shift F F F a (n2w k : word32) = YgxOk (a << k)
Proof
  rpt strip_tac >> `k < 4294967296` by decide_tac >>
  asm_simp_tac std_ss [ygx_shift_def, ygx_value_def, dimindex_32, w2n_n2w, dimword_32, LET_THM, INT_LT, INT_POS, NUM_OF_INT]
QED
Theorem min_runs:
  !a b v. a < 2 ** 63 /\ b < 2 ** 63 ==>
    (y_core_2emin_ddf132ac5ce0_exec_runs (n2w a) (n2w b) v <=> v = n2w (MIN a b))
Proof
  rpt strip_tac >> asm_simp_tac bool_ss [DB.fetch "YugoExport" "y_core_2emin_ddf132ac5ce0_exec_runs_eq", int_of, INT_LT, MIN_DEF] >>
  Cases_on `b < a` >> Cases_on `a < b` >> asm_simp_tac bool_ss [DB.fetch "YugoExec" "ygx_result_11"] >>
  TRY (`F` by decide_tac) >> TRY (`a = b` by decide_tac) >> metis_tac []
QED
Theorem load_runs:
  !data at v. at + 4 <= LENGTH data /\ LENGTH data < 2 ** 63 ==>
    (y_core_2eload_5fbe_5b7606aec8d8_exec_runs data (n2w at) v <=>
     v = ygx_bytes_word (TAKE 4 (DROP at data)))
Proof
  rpt strip_tac >> `at < 2 ** 63` by decide_tac >>
  asm_simp_tac bool_ss [DB.fetch "YugoExport" "y_core_2eload_5fbe_5b7606aec8d8_exec_runs_eq", int_of, ygx_load_bytes_def] >>
  asm_simp_tac std_ss [dimindex_32, LET_THM, INT_ADD, INT_LE, INT_POS, NUM_OF_INT, DB.fetch "YugoExec" "ygx_result_11", ygx_bind_def] >>
  metis_tac []
QED

Theorem byte_word:
  !(b0:word8) (b1:word8) (b2:word8) (b3:word8).
    ygx_bytes_word [b0; b1; b2; b3] = w2w b0 << 24 || w2w b1 << 16 || w2w b2 << 8 || w2w b3 : word32
Proof
  rewrite_tac [ygx_bytes_word_def, FOLDL] >> BETA_TAC >> BBLAST_TAC
QED
Theorem byte_sum:
  !(b0:word8) (b1:word8) (b2:word8) (b3:word8).
    w2n (w2w b0 << 24 || w2w b1 << 16 || w2w b2 << 8 || w2w b3 : word32) =
    w2n b0 * 2 ** 24 + w2n b1 * 2 ** 16 + w2n b2 * 2 ** 8 + w2n b3
Proof
  rpt gen_tac >>
  `w2w b0 << 24 || w2w b1 << 16 || w2w b2 << 8 || w2w b3 =
     w2w b0 * 16777216w + w2w b1 * 65536w + w2w b2 * 256w + w2w b3 : word32` by BBLAST_TAC >>
  pop_assum SUBST1_TAC >>
  EVERY (map (fn q => assume_tac (REWRITE_RULE [dimword_8] (Q.SPEC q (INST_TYPE [``:'a`` |-> ``:8``] w2n_lt)))) [`b0`, `b1`, `b2`, `b3`]) >>
  rewrite_tac [w2w_def, word_add_n2w, word_mul_n2w, w2n_n2w, dimword_32] >> full_simp_tac std_ss [] >>
  `w2n b0 * 16777216 + w2n b1 * 65536 + w2n b2 * 256 + w2n b3 < 4294967296` by decide_tac >> asm_simp_tac std_ss []
QED
Theorem engine_fields:
  (!a b c. y_cabac_2eEngine_field_range_5f (y_cabac_2eEngine_mk a b c) = a) /\
  (!a b c. y_cabac_2eEngine_field_offset_5f (y_cabac_2eEngine_mk a b c) = b) /\
  (!a b c. y_cabac_2eEngine_field_available_5f (y_cabac_2eEngine_mk a b c) = c)
Proof
  simp [DB.fetch "YugoTypes" "y_cabac_2eEngine_f0_def", DB.fetch "YugoTypes" "y_cabac_2eEngine_f1_def", DB.fetch "YugoTypes" "y_cabac_2eEngine_f2_def",
    DB.fetch "YugoTypes" "y_cabac_2eEngine_field_range_5f_def", DB.fetch "YugoTypes" "y_cabac_2eEngine_field_offset_5f_def",
    DB.fetch "YugoTypes" "y_cabac_2eEngine_field_available_5f_def"]
QED
Definition filled_def:
  filled e word skip available =
    y_cabac_2eEngine_mk (y_cabac_2eEngine_field_range_5f e)
      ((y_cabac_2eEngine_field_offset_5f e && ~0xFFFFFFFFw) || w2w ((word : word32) << skip)) (n2w available)
End
Theorem mask_cast:
  (ygx_cast F F T (0xFFFFFFFFw : word64) : word64 ygx_result) = YgxOk 0xFFFFFFFFw
Proof
  EVAL_TAC
QED
Theorem loop_end:
  !n at available data e skip acc r. n < 2 ** 63 /\ skip < 8 ==>
    (y_cabac_2eEngine_2erefill_exec_loop_1 (n2w n) (n2w n) at (n2w available) data e (n2w skip) acc r <=>
     r = (T, filled e acc skip available))
Proof
  rpt strip_tac >> `skip < 2 ** 32 /\ skip < 32` by (simp_tac std_ss [] >> decide_tac) >>
  once_rewrite_tac [DB.fetch "YugoExport" "y_cabac_2eEngine_2erefill_exec_loop_1_eq"] >>
  asm_simp_tac bool_ss [int_of, INT_LT, prim_recTheory.LESS_REFL, mask_cast, count_32, shift_32, widen, ygx_result_11, filled_def, engine_fields] >>
  metis_tac []
QED
Theorem loop_step:
  !i n at available data e skip acc r. i < n /\ n < 4 /\ at + n <= LENGTH data /\ LENGTH data < 2 ** 60 ==>
    (y_cabac_2eEngine_2erefill_exec_loop_1 (n2w i) (n2w n) (n2w at) available data e skip acc r <=>
     y_cabac_2eEngine_2erefill_exec_loop_1 (n2w (i + 1)) (n2w n) (n2w at) available data e skip
       (acc || w2w (EL (at + i) data) << (24 - 8 * i)) r)
Proof
  rpt strip_tac >>
  `i < 2 ** 63 /\ n < 2 ** 63 /\ at + i < 2 ** 63 /\ 8n < 2 ** 63 /\ 8 * i < 2 ** 63 /\ 24n < 2 ** 63 /\ 8 * i <= 24 /\
   24 - 8 * i < 2 ** 32 /\ 24 - 8 * i < 32 /\ i + 1 < 2 ** 63 /\ at + i < LENGTH data` by (full_simp_tac std_ss [] >> decide_tac) >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [DB.fetch "YugoExport" "y_cabac_2eEngine_2erefill_exec_loop_1_eq"])) >>
  asm_simp_tac bool_ss [int_of, INT_LT, int_add, int_mul, int_sub, count_32, shift_32, widen_byte, ygx_result_11, ygx_get_def,
    INT_POS, NUM_OF_INT, LET_THM]
QED
Definition top_bytes_def:
  top_bytes data at n = let b = (\i. if i < n then EL (at + i) data else 0w : word8) in
    (w2w (b 0) << 24 || w2w (b 1) << 16 || w2w (b 2) << 8 || w2w (b 3)) : word32
End
Theorem loop_runs:
  !n at available data e skip r. n < 4 /\ skip < 8 /\ at + n <= LENGTH data /\ LENGTH data < 2 ** 60 ==>
    (y_cabac_2eEngine_2erefill_exec_loop_1 0w (n2w n) (n2w at) (n2w available) data e (n2w skip) 0w r <=>
     r = (T, filled e (top_bytes data at n) skip available))
Proof
  rpt strip_tac >> `n < 2 ** 63` by (simp_tac std_ss [] >> decide_tac) >>
  `n = 0 \/ n = 1 \/ n = 2 \/ n = 3` by decide_tac >> pop_assum SUBST_ALL_TAC >>
  asm_simp_tac std_ss [loop_step, loop_end, top_bytes_def, LET_THM, WORD_OR_CLAUSES, ZERO_SHIFT, w2w_0, WORD_OR_ASSOC]
QED
Theorem top_bytes_value:
  !data at n. n <= 4 /\ at + n <= LENGTH data ==>
    w2n (top_bytes data at n) = bits_value (stream data) (8 * at) (8 * n) * 2 ** (32 - 8 * n)
Proof
  rpt strip_tac >> rewrite_tac [top_bytes_def, LET_THM] >> BETA_TAC >> rewrite_tac [byte_sum] >>
  assume_tac (Q.SPECL [`data`, `at`] byte_value) >> assume_tac (Q.SPECL [`data`, `at + 1`] byte_value) >>
  assume_tac (Q.SPECL [`data`, `at + 2`] byte_value) >> assume_tac (Q.SPECL [`data`, `at + 3`] byte_value) >>
  full_simp_tac std_ss [LEFT_ADD_DISTRIB] >>
  qspecl_then [`8`, `8`, `stream data`, `8 * at`] assume_tac bits_value_add >>
  qspecl_then [`8`, `16`, `stream data`, `8 * at`] assume_tac bits_value_add >>
  qspecl_then [`8`, `24`, `stream data`, `8 * at`] assume_tac bits_value_add >>
  `n = 0 \/ n = 1 \/ n = 2 \/ n = 3 \/ n = 4` by decide_tac >> pop_assum SUBST_ALL_TAC >>
  full_simp_tac std_ss [word_0_n2w, bits_value_def] >> decide_tac
QED
Theorem load_top:
  !data at. at + 4 <= LENGTH data ==> ygx_bytes_word (TAKE 4 (DROP at data)) = top_bytes data at 4
Proof
  rpt strip_tac >>
  `TAKE 4 (DROP at data) = [EL at data; EL (at + 1) data; EL (at + 2) data; EL (at + 3) data]` by
    (match_mp_tac LIST_EQ >> asm_simp_tac std_ss [LENGTH_TAKE, LENGTH_DROP, LENGTH, DECIDE ``a + 4 <= b ==> 4 <= b - a:num``] >>
     rpt strip_tac >> asm_simp_tac arith_ss [EL_TAKE, EL_DROP] >>
     `x = 0 \/ x = 1 \/ x = 2 \/ x = 3` by decide_tac >> asm_simp_tac (srw_ss()) []) >>
  asm_simp_tac std_ss [byte_word, top_bytes_def, LET_THM]
QED
Theorem halves:
  !(a:word64) (w:word32). w2n ((a && ~0xFFFFFFFFw) || w2w w) = w2n a DIV 2 ** 32 * 2 ** 32 + w2n w
Proof
  rpt gen_tac >>
  `(a && ~0xFFFFFFFFw) || w2w w = ((a >>> 32) * 4294967296w) + w2w w` by BBLAST_TAC >>
  pop_assum SUBST1_TAC >>
  assume_tac (REWRITE_RULE [dimword_32] (Q.SPEC `w` (INST_TYPE [``:'a`` |-> ``:32``] w2n_lt))) >>
  assume_tac (REWRITE_RULE [dimword_64] (Q.SPEC `a` (INST_TYPE [``:'a`` |-> ``:64``] w2n_lt))) >>
  `w2n a DIV 4294967296 < 4294967296` by asm_simp_tac std_ss [DIV_LT_X] >>
  `w2n w < 18446744073709551616 /\ w2n a DIV 4294967296 < 18446744073709551616 /\
   w2n a DIV 4294967296 * 4294967296 + w2n w < 18446744073709551616` by decide_tac >>
  `w2n a DIV 4294967296 * 4294967296 < 18446744073709551616` by decide_tac >>
  asm_simp_tac std_ss [word_add_def, word_mul_def, w2w_def, w2n_n2w, w2n_lsr, dimword_64]
QED
Theorem eighths:
  !p. p = p DIV 8 * 8 + p MOD 8 /\ p MOD 8 < 8
Proof
  ACCEPT_TAC (MATCH_MP DIVISION (DECIDE ``0 < 8n``))
QED
Theorem refill_runs:
  !data p needed e r. p <= 8 * LENGTH data /\ LENGTH data < 2 ** 60 /\ needed < 2 ** 63 ==>
    (y_cabac_2eEngine_2erefill_exec_runs e data (n2w p) (n2w needed) r <=>
     let n = MIN 4 (LENGTH data - p DIV 8) in
       r = if 8 * n - p MOD 8 < needed then (F, e)
           else (T, filled e (top_bytes data (p DIV 8) n) (p MOD 8) (8 * n - p MOD 8)))
Proof
  rpt strip_tac >> qabbrev_tac `n = MIN 4 (LENGTH data - p DIV 8)` >>
  qspec_then `p` strip_assume_tac eighths >>
  `p DIV 8 <= LENGTH data` by decide_tac >>
  `n <= 4 /\ p DIV 8 + n <= LENGTH data` by (qunabbrev_tac `n` >> rewrite_tac [MIN_DEF] >> COND_CASES_TAC >> decide_tac) >>
  `p MOD 8 <= 8 * n` by (qunabbrev_tac `n` >> rewrite_tac [MIN_DEF] >> COND_CASES_TAC >> decide_tac) >>
  `p < 2 ** 63 /\ LENGTH data < 2 ** 63 /\ LENGTH data - p DIV 8 < 2 ** 63 /\ 4n < 2 ** 63 /\ n < 2 ** 63 /\ 8n < 2 ** 63 /\
   n * 8 < 2 ** 63 /\ n * 8 - p MOD 8 < 2 ** 63 /\ p MOD 8 <= n * 8 /\ 0n < 2 ** 32 /\ p MOD 8 < 2 ** 32 /\ p MOD 8 < 32` by
    (`LENGTH data < 1152921504606846976` by (qpat_x_assum `LENGTH data < _` mp_tac >> simp_tac std_ss []) >>
     simp_tac std_ss [] >> decide_tac) >>
  asm_simp_tac bool_ss [DB.fetch "YugoExport" "y_cabac_2eEngine_2erefill_exec_runs_eq", LET_THM, int_eighth, ygx_span_count_def,
    int_sub, int_mul, min_runs, low_three, ygx_result_11, UNWIND_THM1, UNWIND_THM2, int_of, INT_LT, INT_INJ, count_32] >>
  qpat_x_assum `p = _ + _` kall_tac >>
  `8 * n = n * 8` by decide_tac >> pop_assum (fn th => rewrite_tac [th]) >>
  Cases_on `n * 8 - p MOD 8 < needed` >- (asm_rewrite_tac [] >> MATCH_ACCEPT_TAC EQ_SYM_EQ) >>
  asm_rewrite_tac [] >> Cases_on `n = 4`
  >- (pop_assum SUBST_ALL_TAC >>
      asm_simp_tac bool_ss [load_runs, load_top, UNWIND_THM1, UNWIND_THM2, mask_cast, shift_32, widen, ygx_result_11, filled_def,
        engine_fields] >> MATCH_ACCEPT_TAC EQ_SYM_EQ) >>
  `n < 4` by decide_tac >> asm_simp_tac bool_ss [loop_runs]
QED
Theorem lsl_value:
  !(w:word32) k. w2n (w << k) = (w2n w * 2 ** k) MOD 2 ** 32
Proof
  rpt gen_tac >> `w << k = n2w (2 ** k * w2n w)` by rewrite_tac [GSYM word_mul_n2w, n2w_w2n, WORD_MUL_LSL] >>
  pop_assum SUBST1_TAC >> rewrite_tac [w2n_n2w, dimword_32] >> simp_tac std_ss [AC MULT_ASSOC MULT_COMM]
QED
Theorem filled_cached:
  !data p n e. n <= 4 /\ p DIV 8 + n <= LENGTH data /\ p MOD 8 <= 8 * n ==>
    cached (stream data)
      (w2n (y_cabac_2eEngine_field_offset_5f (filled e (top_bytes data (p DIV 8) n) (p MOD 8) (8 * n - p MOD 8))))
      (8 * n - p MOD 8) (w2n (y_cabac_2eEngine_field_offset_5f e) DIV 2 ** 32) p
Proof
  rpt strip_tac >> rewrite_tac [filled_def, engine_fields, halves] >> match_mp_tac cached_fill >>
  qspecl_then [`stream data`, `8 * (p DIV 8)`, `n`, `p MOD 8`] mp_tac shifted_bytes >> asm_rewrite_tac [] >>
  asm_simp_tac bool_ss [GSYM top_bytes_value] >>
  `8 * (p DIV 8) + p MOD 8 = p` by
    (qspec_then `p` strip_assume_tac eighths >> decide_tac) >>
  asm_rewrite_tac [] >> strip_tac >>
  `w2n (top_bytes data (p DIV 8) n << (p MOD 8)) = (w2n (top_bytes data (p DIV 8) n) * 2 ** (p MOD 8)) MOD 2 ** 32` by
    rewrite_tac [lsl_value] >>
  `w2n (top_bytes data (p DIV 8) n << (p MOD 8)) < 2 ** 32` by
    simp_tac std_ss [REWRITE_RULE [dimword_32] (INST_TYPE [``:'a`` |-> ``:32``] w2n_lt)] >>
  qexists_tac `w2n (y_cabac_2eEngine_field_offset_5f e)` >> rewrite_tac [] >> rpt conj_tac >>
  TRY (first_assum ACCEPT_TAC) >> TRY decide_tac >> qpat_x_assum `w2n (_ << _) = _` SUBST1_TAC >> first_assum ACCEPT_TAC
QED
val _ = export_theory();
