open HolKernel Parse boolLib bossLib arithmeticTheory listTheory pairTheory wordsTheory wordsLib integerTheory integer_wordTheory intLib blastLib;
open YugoTypesTheory YugoExportTheory YugoExecTheory YugoExecLibTheory;
open CabacSpecTheory CabacAlgTheory CabacStreamTheory CabacReferenceTheory CabacCacheTheory CabacEngineRefillTheory;
val _ = new_theory "CabacRead";
val _ = intLib.deprecate_int ();
val flip = rpt gen_tac >> rewrite_tac [FST, SND] >> MATCH_ACCEPT_TAC EQ_SYM_EQ;

Theorem signed_sub:
  !a b. a < 2 ** 63 /\ b < 2 ** 63 ==>
    ?v. ygx_sub T T (n2w a : word64) (n2w b) = YgxOk v /\ ygx_value T v = &a - &b
Proof
  rpt strip_tac >> qexists_tac `i2w (&a - &b)` >>
  `(2 : int) ** 63 = 9223372036854775808` by EVAL_TAC >>
  `(&a : int) < 9223372036854775808 /\ (&b : int) < 9223372036854775808` by full_simp_tac std_ss [INT_LT] >>
  `-9223372036854775808 <= (&a - &b : int) /\ (&a - &b : int) < 9223372036854775808 /\ (&a - &b : int) <= 9223372036854775807` by
    (ntac 2 (pop_assum mp_tac) >> intLib.ARITH_TAC) >>
  asm_simp_tac bool_ss [ygx_sub_def, int_of, ygx_checked_def, ygx_fits_def, dimindex_64, DECIDE ``64 - 1 = 63n``] >>
  rewrite_tac [ygx_value_def] >> match_mp_tac w2i_i2w >>
  `integer_word$INT_MIN (:64) = -9223372036854775808 /\ integer_word$INT_MAX (:64) = 9223372036854775807` by EVAL_TAC >>
  asm_rewrite_tac [] >> ntac 2 (pop_assum kall_tac) >> ntac 3 (pop_assum mp_tac) >> intLib.ARITH_TAC
QED
Theorem compares:
  (!a b. a < 2 ** 63 /\ b < 2 ** 63 ==> (ygx_value T (n2w a : word64) < ygx_value T (n2w b : word64) <=> a < b)) /\
  (!a b. a < 2 ** 63 /\ b < 2 ** 63 ==> (ygx_value T (n2w a : word64) > ygx_value T (n2w b : word64) <=> b < a))
Proof
  asm_simp_tac bool_ss [int_of, INT_LT, int_gt]
QED
Theorem bits_part:
  !bits q m s n. s + n <= m ==>
    (bits_value bits q m * 2 ** s) MOD 2 ** m DIV 2 ** (m - n) = bits_value bits (q + s) n
Proof
  rpt strip_tac >> qabbrev_tac `t = m - (s + n)` >>
  `m = s + (n + t) /\ m - n = t + s` by (qunabbrev_tac `t` >> decide_tac) >>
  `bits_value bits q m = bits_value bits q s * 2 ** (n + t) + (bits_value bits (q + s) n * 2 ** t + bits_value bits (q + s + n) t)` by
    (qpat_x_assum `m = _` (fn th => CONV_TAC (LAND_CONV (REWRITE_CONV [th]))) >> rewrite_tac [bits_value_add, ADD_ASSOC]) >>
  qabbrev_tac `a = bits_value bits q s` >> qabbrev_tac `b = bits_value bits (q + s) n` >> qabbrev_tac `c = bits_value bits (q + s + n) t` >>
  `b < 2 ** n /\ c < 2 ** t` by (qunabbrev_tac `b` >> qunabbrev_tac `c` >> rewrite_tac [bits_value_bound]) >>
  `bits_value bits q m * 2 ** s = a * 2 ** m + (b * 2 ** t + c) * 2 ** s` by
    (qpat_x_assum `bits_value _ _ m = _` SUBST1_TAC >> qpat_x_assum `m = _` (fn th => CONV_TAC (RAND_CONV (REWRITE_CONV [th]))) >>
     rewrite_tac [EXP_ADD, RIGHT_ADD_DISTRIB] >> simp_tac bool_ss [AC MULT_ASSOC MULT_COMM]) >>
  `b * 2 ** t + c < 2 ** (n + t)` by
    (`SUC b * 2 ** t <= 2 ** n * 2 ** t` by (rewrite_tac [LE_MULT_RCANCEL] >> decide_tac) >>
     pop_assum mp_tac >> rewrite_tac [EXP_ADD, MULT_CLAUSES] >> decide_tac) >>
  `(b * 2 ** t + c) * 2 ** s < 2 ** m` by
    (`2 ** m = 2 ** (n + t) * 2 ** s` by (asm_rewrite_tac [GSYM EXP_ADD] >> AP_TERM_TAC >> decide_tac) >>
     pop_assum SUBST1_TAC >> asm_rewrite_tac [LT_MULT_RCANCEL, two_positive]) >>
  pop_assum mp_tac >> qpat_x_assum `_ * 2 ** s = _` SUBST1_TAC >> strip_tac >>
  drule MOD_MULT >> disch_then (fn th => rewrite_tac [th]) >>
  `2 ** (m - n) = 2 ** s * 2 ** t` by (asm_rewrite_tac [EXP_ADD] >> MATCH_ACCEPT_TAC MULT_COMM) >> pop_assum SUBST1_TAC >>
  asm_simp_tac bool_ss [GSYM DIV_DIV_DIV_MULT, two_positive, MULT_DIV] >> match_mp_tac DIV_MULT >> first_assum ACCEPT_TAC
QED
Theorem load_word:
  !data at v. at + 8 <= LENGTH data /\ LENGTH data < 2 ** 60 ==>
    (y_core_2eload_5fbe_3d53dcbc481b_exec_runs data (n2w at) v <=> v = ygx_bytes_word (TAKE 8 (DROP at data)))
Proof
  rpt strip_tac >> `at < 2 ** 63` by (full_simp_tac std_ss [] >> decide_tac) >>
  asm_simp_tac bool_ss [DB.fetch "YugoExport" "y_core_2eload_5fbe_3d53dcbc481b_exec_runs_eq", int_of, ygx_load_bytes_def] >>
  asm_simp_tac std_ss [dimindex_64, LET_THM, INT_ADD, INT_LE, INT_POS, NUM_OF_INT, ygx_result_11, ygx_bind_def] >> flip
QED
Theorem load_word_value:
  !data at. at + 8 <= LENGTH data ==>
    w2n (ygx_bytes_word (TAKE 8 (DROP at data)) : word64) = bits_value (stream data) (8 * at) 64
Proof
  rpt strip_tac >> qspecl_then [`8`, `data`, `at`] mp_tac load_bits >> asm_simp_tac std_ss []
QED
(* The top n bits of a word shifted left by s. The first right shift by one allows n = 0. *)
Theorem top_part:
  !(w:word64) s n. s < 64 /\ n <= 63 ==>
    w2n (((w << s) >>> 1) >>> (63 - n)) = (w2n w * 2 ** s) MOD 2 ** 64 DIV 2 ** (64 - n)
Proof
  rpt strip_tac >> `64 - n = 1 + (63 - n)` by decide_tac >> pop_assum SUBST1_TAC >>
  rewrite_tac [w2n_lsr, EXP_ADD] >> simp_tac bool_ss [GSYM DIV_DIV_DIV_MULT, two_positive] >>
  `w2n (w << s) = (w2n w * 2 ** s) MOD 2 ** 64` suffices_by (disch_then SUBST1_TAC >> rewrite_tac []) >>
  `w << s = n2w (2 ** s * w2n w)` by rewrite_tac [GSYM word_mul_n2w, n2w_w2n, WORD_MUL_LSL] >>
  pop_assum SUBST1_TAC >> rewrite_tac [w2n_n2w, dimword_64] >> simp_tac std_ss [AC MULT_ASSOC MULT_COMM]
QED
Theorem bits_middle:
  !bits q m s n. s + n <= m ==>
    (bits_value bits q m DIV 2 ** (m - s - n)) MOD 2 ** n = bits_value bits (q + s) n
Proof
  rpt strip_tac >> qabbrev_tac `t = m - s - n` >> `m = (s + n) + t` by (qunabbrev_tac `t` >> decide_tac) >>
  pop_assum SUBST1_TAC >> rewrite_tac [Q.SPECL [`t`, `s + n`] bits_value_add] >>
  asm_simp_tac bool_ss [DIV_MULT, bits_value_bound] >> rewrite_tac [bits_value_add] >>
  asm_simp_tac bool_ss [MOD_MULT, bits_value_bound]
QED
Theorem or_adds:
  !(v:word64) x k. 1 <= k /\ k <= 8 ==> (v << k) || (x && n2w (2 ** k - 1)) = (v << k) + (x && n2w (2 ** k - 1))
Proof
  rpt strip_tac >> match_mp_tac (GSYM WORD_ADD_OR) >>
  asm_simp_tac (srw_ss()) [fcpTheory.CART_EQ, word_and_def, word_lsl_def, fcpTheory.FCP_BETA, word_0, word_index, bitTheory.BIT_EXP_SUB1] >>
  rpt strip_tac >> decide_tac
QED
Theorem byte_wide:
  !b:word8. (ygx_cast F T T b : word64 ygx_result) = YgxOk (n2w (w2n b))
Proof
  gen_tac >> assume_tac (REWRITE_RULE [dimword_8] (Q.SPEC `b` (INST_TYPE [``:'a`` |-> ``:8``] w2n_lt))) >>
  `w2n b < 2 ** 63` by (simp_tac std_ss [] >> decide_tac) >>
  asm_simp_tac bool_ss [ygx_cast_def, LET_THM, ygx_value_def, i2w_num, fits_int, dimindex_64]
QED
Theorem int_left:
  !(a:word64) k. k < 64 ==> ygx_shift F T T a (n2w k : word64) = YgxOk (a << k)
Proof
  rpt strip_tac >> `k < 2 ** 63` by (simp_tac std_ss [] >> decide_tac) >>
  asm_simp_tac std_ss [ygx_shift_def, int_of, dimindex_64, LET_THM, INT_LE, INT_LT, INT_POS, NUM_OF_INT]
QED
Theorem shift_plain:
  !(w:'a word) k. ~word_msb w ==> w >> k = w >>> k
Proof
  rpt strip_tac >> asm_simp_tac (srw_ss()) [fcpTheory.CART_EQ, word_asr_def, word_lsr_def, fcpTheory.FCP_BETA] >>
  rpt strip_tac >> Cases_on `dimindex (:'a) <= i + k` >> asm_simp_tac arith_ss []
QED
Theorem int_right:
  !a k. a < 256 /\ k < 64 ==> ygx_shift T T T (n2w a : word64) (n2w k : word64) = YgxOk (n2w (a DIV 2 ** k))
Proof
  rpt strip_tac >> `k < 2 ** 63` by (simp_tac std_ss [] >> decide_tac) >>
  `a < 2 ** 63` by (simp_tac std_ss [] >> decide_tac) >>
  `(n2w a : word64) >> k = n2w a >>> k` by
    (match_mp_tac shift_plain >> asm_simp_tac std_ss [word_msb_n2w, dimindex_64, bitTheory.NOT_BIT_GT_TWOEXP]) >>
  `(n2w a : word64) >>> k = n2w (a DIV 2 ** k)` by
    (rewrite_tac [GSYM w2n_11, w2n_lsr, w2n_n2w, dimword_64] >>
     `a < 18446744073709551616` by decide_tac >>
     `a DIV 2 ** k <= a` by (match_mp_tac DIV_LESS_EQ >> rewrite_tac [two_positive]) >>
     `a DIV 2 ** k < 18446744073709551616` by decide_tac >> asm_simp_tac std_ss []) >>
  asm_simp_tac std_ss [ygx_shift_def, int_of, dimindex_64, LET_THM, INT_LE, INT_LT, INT_POS, NUM_OF_INT]
QED
Theorem byte_step:
  !data q j k. 1 <= k /\ k <= 8 - (q + j) MOD 8 /\ (q + j) DIV 8 < LENGTH data ==>
    (n2w (bits_value (stream data) q j) << k ||
       (n2w (w2n (EL ((q + j) DIV 8) data) DIV 2 ** (8 - (q + j) MOD 8 - k)) && n2w (2 ** k - 1))) : word64 =
    n2w (bits_value (stream data) q (j + k))
Proof
  rpt strip_tac >> `(q + j) DIV 8 * 8 + (q + j) MOD 8 = q + j /\ (q + j) MOD 8 < 8` by metis_tac [eighths] >>
  `k <= 8 /\ (q + j) MOD 8 + k <= 8 /\ 8 * ((q + j) DIV 8) + (q + j) MOD 8 = q + j` by decide_tac >>
  asm_simp_tac bool_ss [or_adds, WORD_AND_EXP_SUB1] >>
  qspecl_then [`stream data`, `8 * ((q + j) DIV 8)`, `8`, `(q + j) MOD 8`, `k`] mp_tac bits_middle >>
  asm_rewrite_tac [byte_value] >> disch_then SUBST1_TAC >>
  rewrite_tac [WORD_MUL_LSL, word_mul_n2w, word_add_n2w, bits_value_add] >> simp_tac bool_ss [AC MULT_ASSOC MULT_COMM]
QED
Theorem small_shift:
  !k. k <= 8 ==> ygx_shift F T T (1w : word64) (n2w k : word64) = YgxOk (n2w (2 ** k)) /\
    ygx_sub T T (n2w (2 ** k) : word64) 1w = YgxOk (n2w (2 ** k - 1))
Proof
  rpt strip_tac >- (`k < 64` by decide_tac >> asm_simp_tac bool_ss [int_left] >> rewrite_tac [WORD_MUL_LSL, WORD_MULT_CLAUSES]) >>
  match_mp_tac int_sub >> `2 ** k <= 2 ** 8 /\ 0 < 2 ** k` by (rewrite_tac [two_positive] >> match_mp_tac EXP_BASE_LEQ_MONO_IMP >> decide_tac) >>
  full_simp_tac std_ss [] >> decide_tac
QED
Theorem loop_read:
  !n j data q r. q + j + n <= 8 * LENGTH data /\ LENGTH data < 2 ** 60 /\ n <= 32 ==>
    (y_codec_5fbits_2eread_exec_loop_1 data (n2w n) (n2w (q + j)) (n2w (bits_value (stream data) q j)) r <=>
     r = (y_Result_3ci64_2c_20i32_3e_c0 (n2w (bits_value (stream data) q (j + n))), n2w (q + j + n)))
Proof
  completeInduct_on `n` >> rpt strip_tac >> once_rewrite_tac [DB.fetch "YugoExport" "y_codec_5fbits_2eread_exec_loop_1_eq"] >>
  `n < 2 ** 63 /\ 0n < 2 ** 63` by (simp_tac std_ss [] >> decide_tac) >> asm_simp_tac bool_ss [compares] >>
  Cases_on `n = 0`
  >- (pop_assum SUBST_ALL_TAC >> rewrite_tac [prim_recTheory.LESS_REFL, ADD_CLAUSES, ygx_result_11] >> flip) >>
  `(q + j) DIV 8 * 8 + (q + j) MOD 8 = q + j /\ (q + j) MOD 8 < 8` by metis_tac [eighths] >>
  qabbrev_tac `at = (q + j) DIV 8` >> qabbrev_tac `s = (q + j) MOD 8` >> qabbrev_tac `k = MIN n (8 - s)` >>
  `0 < n /\ 1 <= k /\ k <= 8 - s /\ k <= n` by (qunabbrev_tac `k` >> rewrite_tac [MIN_DEF] >> COND_CASES_TAC >> decide_tac) >>
  `at < LENGTH data /\ k <= 8 /\ k < 64 /\ 8 - s - k < 64 /\ s <= 8 /\ LENGTH data < 1152921504606846976` by
    (qpat_x_assum `LENGTH data < _` mp_tac >> simp_tac std_ss [] >> decide_tac) >>
  `8n < 2 ** 63 /\ 8 - s < 2 ** 63 /\ q + j < 2 ** 63 /\ at < 2 ** 63 /\ k < 2 ** 63 /\ q + j + k < 2 ** 63` by (simp_tac std_ss [] >> decide_tac) >>
  `w2n (EL at data) < 256` by rewrite_tac [REWRITE_RULE [dimword_8] (INST_TYPE [``:'a`` |-> ``:8``] w2n_lt)] >>
  asm_simp_tac bool_ss [low_three, int_sub, min_runs, int_left, int_eighth, int_of, ygx_get_def, INT_LT, INT_POS, NUM_OF_INT, LET_THM,
    byte_wide, int_right, small_shift, int_add, ygx_result_11, UNWIND_THM1, UNWIND_THM2] >>
  `(q + j) DIV 8 = at /\ (q + j) MOD 8 = s` by (qunabbrev_tac `at` >> qunabbrev_tac `s` >> rewrite_tac []) >>
  qspecl_then [`data`, `q`, `j`, `k`] mp_tac byte_step >> asm_rewrite_tac [] >> disch_then SUBST1_TAC >>
  first_x_assum (qspec_then `n - k` mp_tac) >> `n - k < n` by decide_tac >> asm_rewrite_tac [] >>
  disch_then (qspecl_then [`j + k`, `data`, `q`, `r`] mp_tac) >>
  `q + (j + k) + (n - k) = q + j + n /\ n - k <= 32 /\ j + k + (n - k) = j + n /\ q + (j + k) = q + j + k` by decide_tac >>
  asm_rewrite_tac []
QED
Theorem count_64:
  !k. k < 2 ** 63 ==> (ygx_cast T F T (n2w k : word64) : word64 ygx_result) = YgxOk (n2w k)
Proof
  rpt strip_tac >> `k < 2 ** 64` by (full_simp_tac std_ss [] >> decide_tac) >>
  asm_simp_tac bool_ss [ygx_cast_def, LET_THM, int_of, i2w_num, fits_num, dimindex_64]
QED
Theorem wide_right:
  !(a:word64) k. k < 64 ==> ygx_shift T F F a (n2w k : word64) = YgxOk (a >>> k)
Proof
  rpt strip_tac >> `k < 18446744073709551616` by decide_tac >>
  asm_simp_tac std_ss [ygx_shift_def, ygx_value_def, dimindex_64, w2n_n2w, dimword_64, LET_THM, INT_LT, INT_POS, NUM_OF_INT]
QED
Theorem to_int:
  !k. k < 2 ** 63 ==> (ygx_cast F T T (n2w k : word64) : word64 ygx_result) = YgxOk (n2w k)
Proof
  rpt strip_tac >> `k < dimword (:64)` by (full_simp_tac std_ss [dimword_64] >> decide_tac) >>
  asm_simp_tac bool_ss [ygx_cast_def, LET_THM, ygx_value_def, w2n_n2w, LESS_MOD, i2w_num, fits_int, dimindex_64]
QED
Theorem word_read:
  !data at s n. at + 8 <= LENGTH data /\ s < 8 /\ n <= 32 ==>
    ((ygx_bytes_word (TAKE 8 (DROP at data)) : word64) << s) >>> 1 >>> (63 - n) = n2w (bits_value (stream data) (at * 8 + s) n) /\
    bits_value (stream data) (at * 8 + s) n < 2 ** 63
Proof
  rpt gen_tac >> strip_tac >> `s < 64 /\ n <= 63 /\ s + n <= 64 /\ n <= 63` by decide_tac >> conj_tac
  >- (`w2n (((ygx_bytes_word (TAKE 8 (DROP at data)) : word64) << s) >>> 1 >>> (63 - n)) = bits_value (stream data) (8 * at + s) n` by
        (asm_simp_tac bool_ss [top_part, load_word_value] >> match_mp_tac bits_part >> first_assum ACCEPT_TAC) >>
      metis_tac [n2w_w2n, MULT_COMM]) >>
  match_mp_tac LESS_LESS_EQ_TRANS >> qexists_tac `2 ** n` >> rewrite_tac [bits_value_bound] >>
  match_mp_tac EXP_BASE_LEQ_MONO_IMP >> decide_tac
QED
Theorem read_runs:
  !data p n r. n <= 32 /\ p < 2 ** 63 /\ LENGTH data < 2 ** 60 ==>
    (y_codec_5fbits_2eread_exec_runs data (n2w p) (n2w n) r <=>
     r = if p + n <= 8 * LENGTH data then (y_Result_3ci64_2c_20i32_3e_c0 (n2w (bits_value (stream data) p n)), n2w (p + n))
         else (y_Result_3ci64_2c_20i32_3e_c1 0xFFFFFFEAw, n2w p))
Proof
  rpt strip_tac >> `LENGTH data < 1152921504606846976` by (qpat_x_assum `LENGTH data < _` mp_tac >> simp_tac std_ss []) >>
  `n < 2 ** 63 /\ 0n < 2 ** 63 /\ 32n < 2 ** 63 /\ 8n < 2 ** 63 /\ 1n < 2 ** 63 /\ LENGTH data < 2 ** 63 /\ LENGTH data * 8 < 2 ** 63` by
    (simp_tac std_ss [] >> decide_tac) >>
  `~(n < 0) /\ ~(32 < n) /\ ~(p < 0)` by decide_tac >>
  `p DIV 8 * 8 + p MOD 8 = p /\ p MOD 8 < 8` by metis_tac [eighths] >>
  `p DIV 8 < 2 ** 63` by (qpat_x_assum `p < 2 ** 63` mp_tac >> qpat_x_assum `_ = p` mp_tac >> rpt (pop_assum kall_tac) >> decide_tac) >>
  `?v. ygx_sub T T (n2w (LENGTH data * 8) : word64) (n2w n) = YgxOk v /\ ygx_value T v = &(LENGTH data * 8) - &n` by
    (match_mp_tac signed_sub >> asm_rewrite_tac []) >>
  `?v. ygx_sub T T (n2w (LENGTH data) : word64) 8w = YgxOk v /\ ygx_value T v = &(LENGTH data) - &8` by
    (match_mp_tac signed_sub >> asm_rewrite_tac []) >>
  `(&p > (&(LENGTH data * 8) - &n : int) <=> ~(p + n <= 8 * LENGTH data)) /\
   (&(p DIV 8) <= (&(LENGTH data) - &8 : int) <=> p DIV 8 + 8 <= LENGTH data)` by (rpt (pop_assum kall_tac) >> intLib.ARITH_TAC) >>
  asm_simp_tac bool_ss [DB.fetch "YugoExport" "y_codec_5fbits_2eread_exec_runs_eq", compares, ygx_span_count_def, int_mul, int_of,
    int_eighth, ygx_result_11, UNWIND_THM1, UNWIND_THM2] >>
  Cases_on `p + n <= 8 * LENGTH data` >> asm_rewrite_tac [] >> TRY (flip >> NO_TAC) >>
  Cases_on `p DIV 8 + 8 <= LENGTH data` >> asm_rewrite_tac []
  >- (`p MOD 8 < 64 /\ p MOD 8 < 2 ** 63 /\ 63 - n < 64 /\ 63 - n < 2 ** 63 /\ 63n < 2 ** 63 /\ n <= 63 /\ p + n < 2 ** 63 /\ 1n < 64` by
        (simp_tac std_ss [] >> decide_tac) >>
      qspecl_then [`data`, `p DIV 8`, `p MOD 8`, `n`] mp_tac word_read >> asm_rewrite_tac [] >> strip_tac >>
      asm_simp_tac bool_ss [load_word, low_three, count_64, shift_left, wide_right, int_sub, int_add, to_int, ygx_result_11,
        UNWIND_THM1, UNWIND_THM2] >> flip) >>
  qspecl_then [`n`, `0`, `data`, `p`, `r`] mp_tac loop_read >> asm_rewrite_tac [ADD_CLAUSES, bits_value_def]
QED
val _ = export_theory();
