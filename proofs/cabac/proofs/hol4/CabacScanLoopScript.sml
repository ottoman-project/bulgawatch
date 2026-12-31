open HolKernel Parse boolLib bossLib arithmeticTheory listTheory rich_listTheory pairTheory;
open wordsTheory wordsLib blastLib CabacSpecTheory CabacScanSpecTheory;
val _ = new_theory "CabacScanLoop";

Definition scanned_def:
  scanned bits d0 contexts flags seen d rest <=>
    LENGTH seen = LENGTH flags /\ LENGTH flags + LENGTH rest = LENGTH contexts /\
    read_significance bits d0 contexts =
      let (more, d1, rest1) = read_significance bits d rest in (flags ++ more, d1, seen ++ rest1)
End
Theorem scanned_start:
  !bits d contexts. scanned bits d contexts [] [] d contexts
Proof
  rpt gen_tac >> rewrite_tac [scanned_def, LENGTH, ADD_CLAUSES, APPEND] >>
  Cases_on `read_significance bits d contexts` >> Cases_on `r` >>
  simp_tac bool_ss [LET_THM, UNCURRY_DEF]
QED
Theorem scanned_insignificant:
  !bits d0 contexts flags seen d sig last rest d1 sig1.
    scanned bits d0 contexts flags seen d ((sig, last) :: rest) /\
    decode_decision bits d sig = (0, d1, sig1) ==>
    scanned bits d0 contexts (flags ++ [F]) (seen ++ [(sig1, last)]) d1 rest
Proof
  rewrite_tac [scanned_def, LENGTH, LENGTH_APPEND] >> rpt strip_tac >> TRY decide_tac >>
  asm_rewrite_tac [read_significance_def] >> simp_tac bool_ss [LET_THM, UNCURRY_DEF] >>
  Cases_on `read_significance bits d1 rest` >> Cases_on `r` >>
  simp_tac bool_ss [LET_THM, UNCURRY_DEF, GSYM APPEND_ASSOC, APPEND]
QED
Theorem scanned_significant:
  !bits d0 contexts flags seen d sig last rest significant d1 sig1 ends d2 last1.
    scanned bits d0 contexts flags seen d ((sig, last) :: rest) /\
    decode_decision bits d sig = (significant, d1, sig1) /\ significant <> 0 /\
    decode_decision bits d1 last = (ends, d2, last1) /\ ends <> 1 ==>
    scanned bits d0 contexts (flags ++ [T]) (seen ++ [(sig1, last1)]) d2 rest
Proof
  rewrite_tac [scanned_def, LENGTH, LENGTH_APPEND] >> rpt strip_tac >> TRY decide_tac >>
  asm_rewrite_tac [read_significance_def] >> simp_tac bool_ss [LET_THM, UNCURRY_DEF] >>
  asm_rewrite_tac [] >> simp_tac bool_ss [LET_THM, UNCURRY_DEF] >> asm_rewrite_tac [] >>
  Cases_on `read_significance bits d2 rest` >> Cases_on `r` >>
  simp_tac bool_ss [LET_THM, UNCURRY_DEF, GSYM APPEND_ASSOC, APPEND]
QED
Theorem scanned_last:
  !bits d0 contexts flags seen d sig last rest significant d1 sig1 d2 last1.
    scanned bits d0 contexts flags seen d ((sig, last) :: rest) /\
    decode_decision bits d sig = (significant, d1, sig1) /\ significant <> 0 /\
    decode_decision bits d1 last = (1, d2, last1) ==>
    read_significance bits d0 contexts = (flags ++ [T], d2, seen ++ (sig1, last1) :: rest)
Proof
  rewrite_tac [scanned_def] >> rpt strip_tac >>
  asm_rewrite_tac [read_significance_def] >> simp_tac bool_ss [LET_THM, UNCURRY_DEF] >>
  asm_rewrite_tac [] >> simp_tac bool_ss [LET_THM, UNCURRY_DEF]
QED
Theorem scanned_all:
  !bits d0 contexts flags seen d.
    scanned bits d0 contexts flags seen d [] ==>
    read_significance bits d0 contexts = (flags ++ [T], d, seen)
Proof
  rewrite_tac [scanned_def, read_significance_def] >> rpt strip_tac >> asm_rewrite_tac [] >>
  simp_tac bool_ss [LET_THM, UNCURRY_DEF, APPEND_NIL]
QED

Definition flag_mask_def:
  flag_mask [] = 0w : word64 /\
  flag_mask (f :: fs) = (if f then 0x8000000000000000w else 0w) || (flag_mask fs >>> 1)
End
Theorem flag_mask_append:
  !flags more. flag_mask (flags ++ more) = flag_mask flags || (flag_mask more >>> LENGTH flags)
Proof
  Induct >> rpt gen_tac
  >- rewrite_tac [APPEND, LENGTH, flag_mask_def, SHIFT_ZERO, WORD_OR_CLAUSES] >>
  asm_rewrite_tac [APPEND, LENGTH, flag_mask_def, GSYM LSR_BITWISE, LSR_ADD, ADD1, WORD_OR_ASSOC]
QED
Theorem flag_mask_bit:
  !flags k. k < 64 ==> (word_bit (63 - k) (flag_mask flags) <=> k < LENGTH flags /\ EL k flags)
Proof
  Induct
  >- (rpt strip_tac >> rewrite_tac [flag_mask_def, LENGTH, word_bit_0] >> decide_tac) >>
  rpt strip_tac >>
  `63 - k <= dimindex (:64) - 1 /\ 63 - k < dimindex (:64)` by simp_tac arith_ss [dimindex_64] >>
  asm_simp_tac bool_ss [flag_mask_def, LENGTH, word_bit_def, word_or_def, fcpTheory.FCP_BETA, word_lsr_def] >>
  rewrite_tac [dimindex_64] >>
  `(if h then 0x8000000000000000w else 0w : word64) ' (63 - k) <=> h /\ k = 0` by
    (`0x8000000000000000w = n2w (2 ** 63) : word64` by EVAL_TAC >> pop_assum SUBST1_TAC >>
     Cases_on `h` >> asm_simp_tac bool_ss [n2w_def, fcpTheory.FCP_BETA, bitTheory.BIT_TWO_POW, bitTheory.BIT_ZERO] >>
     decide_tac) >>
  asm_rewrite_tac [] >> Cases_on `k`
  >- simp_tac arith_ss [EL, HD] >>
  `n < 64` by decide_tac >> first_x_assum (drule_then (assume_tac o GSYM)) >>
  `63 - SUC n + 1 < 64 /\ 63 - SUC n + 1 = 63 - n /\ 63 - n <= dimindex (:64) - 1` by
    (rewrite_tac [dimindex_64] >> decide_tac) >>
  asm_simp_tac bool_ss [EL, TL, LESS_MONO_EQ, numTheory.NOT_SUC, word_bit_def] >> metis_tac []
QED
val _ = export_theory();
