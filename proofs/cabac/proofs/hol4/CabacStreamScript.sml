open HolKernel Parse boolLib bossLib arithmeticTheory listTheory rich_listTheory wordsTheory wordsLib numLib blastLib intLib;
open CabacSpecTheory CabacAlgTheory YugoExecTheory;
val _ = new_theory "CabacStream";
val _ = intLib.deprecate_int ();

Definition stream_def:
  stream (data:word8 list) p = word_bit (7 - p MOD 8) (EL (p DIV 8) data)
End
Theorem byte_bits:
  !b:word8. w2n b = 128 * (if word_bit 7 b then 1 else 0) + 64 * (if word_bit 6 b then 1 else 0) +
    32 * (if word_bit 5 b then 1 else 0) + 16 * (if word_bit 4 b then 1 else 0) +
    8 * (if word_bit 3 b then 1 else 0) + 4 * (if word_bit 2 b then 1 else 0) +
    2 * (if word_bit 1 b then 1 else 0) + (if word_bit 0 b then 1 else 0)
Proof
  `EVERY (\n. let b = n2w n : word8 in w2n b = 128 * (if word_bit 7 b then 1 else 0) + 64 * (if word_bit 6 b then 1 else 0) +
    32 * (if word_bit 5 b then 1 else 0) + 16 * (if word_bit 4 b then 1 else 0) +
    8 * (if word_bit 3 b then 1 else 0) + 4 * (if word_bit 2 b then 1 else 0) +
    2 * (if word_bit 1 b then 1 else 0) + (if word_bit 0 b then 1 else 0)) (COUNT_LIST 256)` by EVAL_TAC >>
  gen_tac >> pop_assum mp_tac >> simp_tac bool_ss [EVERY_MEM, MEM_COUNT_LIST] >>
  disch_then (qspec_then `w2n b` mp_tac) >>
  `w2n b < 256` by metis_tac [w2n_lt, dimword_8] >>
  asm_simp_tac bool_ss [LET_THM, n2w_w2n]
QED
Theorem eight_bits:
  !bits p. bits_value bits p 8 = 128 * bit_at bits (p + 0) + 64 * bit_at bits (p + 1) +
    32 * bit_at bits (p + 2) + 16 * bit_at bits (p + 3) + 8 * bit_at bits (p + 4) +
    4 * bit_at bits (p + 5) + 2 * bit_at bits (p + 6) + bit_at bits (p + 7)
Proof
  simp_tac arith_ss [bits_value_def, SUC_RULE (CONJUNCT2 bits_value_def)]
QED
Theorem byte_value:
  !data i. bits_value (stream data) (8 * i) 8 = w2n (EL i data)
Proof
  rpt gen_tac >>
  `!j. j < 8 ==> (8 * i + j) DIV 8 = i /\ (8 * i + j) MOD 8 = j` by
    (rpt strip_tac >> once_rewrite_tac [MULT_COMM] >> asm_simp_tac arith_ss [DIV_MULT, MOD_MULT]) >>
  `!j. j < 8 ==> bit_at (stream data) (8 * i + j) = if word_bit (7 - j) (EL i data) then 1 else 0` by
    (rpt strip_tac >> asm_simp_tac bool_ss [bit_at_def, stream_def]) >>
  asm_simp_tac bool_ss [eight_bits, DECIDE ``0n < 8 /\ 1n < 8 /\ 2n < 8 /\ 3n < 8 /\ 4n < 8 /\
    5n < 8 /\ 6n < 8 /\ 7n < 8``] >>
  CONV_TAC (RAND_CONV (REWR_CONV byte_bits)) >> simp_tac arith_ss []
QED
Theorem append_byte:
  !(w:word64) (b:word8). w2n w < 2 ** 56 ==> w2n ((w @@ b) : word64) = w2n w * 2 ** 8 + w2n b
Proof
  rpt strip_tac >>
  `(w @@ b) : word64 = w * 256w + w2w b` by BBLAST_TAC >>
  `w2n b < 256` by metis_tac [w2n_lt, dimword_8] >>
  pop_assum mp_tac >> pop_assum SUBST1_TAC >> strip_tac >>
  Cases_on `w` >> Cases_on `b` >> fs [word_mul_n2w, w2w_n2w, word_add_n2w, w2w_def, bitTheory.BITS_ZERO3]
QED
Theorem load_bits:
  !n data i. n <= 8 /\ i + n <= LENGTH data ==>
    w2n (ygx_bytes_word (TAKE n (DROP i data)) : word64) = bits_value (stream data) (8 * i) (8 * n)
Proof
  Induct >> rpt strip_tac
  >- simp [ygx_bytes_word_def, bits_value_def] >>
  `n <= 8 /\ i + n <= LENGTH data /\ i + n < LENGTH data` by decide_tac >>
  `TAKE (SUC n) (DROP i data) = SNOC (EL (i + n) data) (TAKE n (DROP i data))` by
    (`n < LENGTH (DROP i data)` by simp [] >>
     asm_simp_tac bool_ss [GSYM SNOC_EL_TAKE] >> simp [EL_DROP]) >>
  `w2n (ygx_bytes_word (TAKE n (DROP i data)) : word64) = bits_value (stream data) (8 * i) (8 * n)` by
    metis_tac [] >>
  `bits_value (stream data) (8 * i) (8 * n) < 2 ** 56` by
    (irule LESS_LESS_EQ_TRANS >> qexists_tac `2 ** (8 * n)` >> rewrite_tac [bits_value_bound] >>
     irule EXP_BASE_LEQ_MONO_IMP >> decide_tac) >>
  `ygx_bytes_word (SNOC (EL (i + n) data) (TAKE n (DROP i data))) : word64 =
     (ygx_bytes_word (TAKE n (DROP i data)) : word64) @@ (EL (i + n) data)` by
    simp_tac bool_ss [ygx_bytes_word_def, FOLDL_SNOC] >>
  `w2n (ygx_bytes_word (TAKE n (DROP i data)) : word64) < 2 ** 56` by metis_tac [] >>
  asm_simp_tac bool_ss [append_byte] >>
  `8 * SUC n = 8 * n + 8 /\ 8 * i + 8 * n = 8 * (i + n)` by decide_tac >>
  asm_simp_tac bool_ss [bits_value_add, byte_value]
QED
Theorem middle_part:
  !a b c. b < 36028797018963968 /\ c < 512 ==>
    (a * 18446744073709551616 + (b * 512 + c)) MOD 18446744073709551616 DIV 512 = b
Proof
  rpt strip_tac >> `b * 512 + c < 18446744073709551616` by decide_tac >>
  asm_simp_tac bool_ss [MOD_MULT] >> irule DIV_MULT >> first_assum ACCEPT_TAC
QED
Theorem shifted_part:
  !(w:word64) k. w2n ((w << k) >>> 9) = ((w2n w * 2 ** k) MOD 18446744073709551616) DIV 512
Proof
  rpt gen_tac >> simp_tac std_ss [w2n_lsr, WORD_MUL_LSL, word_mul_def, w2n_n2w, dimword_64] >>
  `0 < 18446744073709551616 : num` by decide_tac >>
  metis_tac [MOD_TIMES2, MOD_MOD, MULT_COMM]
QED
Theorem two_power:
  !k. 0 < 2 ** k
Proof
  simp []
QED
Theorem powers:
  !k. k < 8 ==> 2 ** (55 + (9 - k)) * 2 ** k = 18446744073709551616 /\ 2 ** (9 - k) * 2 ** k = 512
Proof
  gen_tac >> strip_tac >>
  `k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7` by decide_tac >>
  pop_assum SUBST1_TAC >> simp []
QED
Theorem scaled_below:
  !k c. k < 8 /\ c < 2 ** (9 - k) ==> c * 2 ** k < 512
Proof
  rpt strip_tac >>
  `c * 2 ** k < 2 ** (9 - k) * 2 ** k` by asm_simp_tac bool_ss [LT_MULT_RCANCEL, two_power] >>
  metis_tac [powers]
QED
Theorem word_part:
  !bits p (w:word64) k. w2n w = bits_value bits p 64 /\ k < 8 ==>
    w2n ((w << k) >>> 9) = bits_value bits (p + k) 55
Proof
  rpt strip_tac >>
  `64 = k + (55 + (9 - k)) /\ 64 - k = 55 + (9 - k)` by decide_tac >>
  `bits_value bits p 64 = bits_value bits p k * 2 ** (55 + (9 - k)) +
     (bits_value bits (p + k) 55 * 2 ** (9 - k) + bits_value bits (p + k + 55) (9 - k))` by
    metis_tac [bits_value_add] >>
  `bits_value bits (p + k) 55 < 2 ** 55 /\ bits_value bits (p + k + 55) (9 - k) < 2 ** (9 - k)` by
    rewrite_tac [bits_value_bound] >>
  ntac 2 (pop_assum mp_tac) >> pop_assum mp_tac >>
  qabbrev_tac `a = bits_value bits p k` >> qabbrev_tac `b = bits_value bits (p + k) 55` >>
  qabbrev_tac `c = bits_value bits (p + k + 55) (9 - k)` >> rpt strip_tac >>
  rewrite_tac [shifted_part] >>
  qpat_x_assum `w2n w = _` SUBST1_TAC >> qpat_x_assum `_ = a * _ + _` SUBST1_TAC >>
  `2 ** (55 + (9 - k)) * 2 ** k = 18446744073709551616 /\ 2 ** (9 - k) * 2 ** k = 512 /\
   c * 2 ** k < 512` by metis_tac [powers, scaled_below] >>
  `b < 36028797018963968` by
    (`2 ** 55 = 36028797018963968 : num` by simp [] >> metis_tac []) >>
  asm_simp_tac bool_ss [RIGHT_ADD_DISTRIB, GSYM MULT_ASSOC] >>
  irule middle_part >> rpt conj_tac >> first_assum ACCEPT_TAC
QED
val _ = export_theory();
