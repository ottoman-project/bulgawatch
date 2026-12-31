open HolKernel Parse boolLib bossLib arithmeticTheory listTheory rich_listTheory wordsTheory wordsLib blastLib;
open arm8_stepTheory YugoExecTheory YugoExecLibTheory YugoArm8Theory intLib;
open MachineTheory CabacSpecTheory CabacAlgTheory CabacStreamTheory;
val _ = new_theory "CabacWindow";
val _ = intLib.deprecate_int ();

Definition swap_def:
  swap (x:word64) : word64 = (((((7 >< 0) x) : word8) @@
    (((((15 >< 8) x) : word8) @@
    (((((23 >< 16) x) : word8) @@
    (((((31 >< 24) x) : word8) @@
    (((((39 >< 32) x) : word8) @@
    (((((47 >< 40) x) : word8) @@
    (((((55 >< 48) x) : word8) @@
    ((63 >< 56) x : word8)) : 16 word)) : 24 word)) : 32 word)) : 40 word)) : 48 word)) : 56 word)) : 64 word)
End
Definition refill_word_def:
  refill_word (gap:word64) (word:word64) (from:word64) =
    (gap && 0xff80000000000000w) || (~(word << w2n (from && 7w)) >>> 9)
End
Theorem refill_sum:
  !(g:word64) x. (g && 0xff80000000000000w) || (~x >>> 9) =
    (g >>> 55) << 55 + (0x7fffffffffffffw - x >>> 9)
Proof
  BBLAST_TAC
QED
Theorem refill_value:
  !g x. w2n ((g && 0xff80000000000000w) || (~x >>> 9) : word64) =
    w2n g DIV 2 ** 55 * 2 ** 55 + (2 ** 55 - 1 - w2n (x >>> 9))
Proof
  rpt gen_tac >> rewrite_tac [refill_sum] >>
  `2 ** 55 = 36028797018963968 /\ 2 ** 9 = 512` by simp [] >>
  `w2n g < 18446744073709551616` by metis_tac [w2n_lt, dimword_64] >>
  `w2n (x >>> 9) < 36028797018963968` by
    (`w2n x < 18446744073709551616` by metis_tac [w2n_lt, dimword_64] >>
     asm_simp_tac arith_ss [w2n_lsr, DIV_LT_X]) >>
  `w2n g DIV 36028797018963968 < 512` by asm_simp_tac arith_ss [DIV_LT_X] >>
  `x >>> 9 <=+ 0x7fffffffffffffw` by asm_simp_tac arith_ss [WORD_LS, w2n_n2w, dimword_64] >>
  `w2n (0x7fffffffffffffw - x >>> 9) = 36028797018963967 - w2n (x >>> 9)` by
    asm_simp_tac arith_ss [word_sub_w2n, w2n_n2w, dimword_64] >>
  `w2n ((g >>> 55) << 55) = w2n g DIV 36028797018963968 * 36028797018963968` by
    asm_simp_tac arith_ss [WORD_MUL_LSL, word_mul_def, w2n_n2w, w2n_lsr, dimword_64] >>
  asm_simp_tac arith_ss [word_add_def, w2n_n2w, dimword_64]
QED
Theorem low_three:
  !p. w2n (n2w p && 7w : word64) = p MOD 8
Proof
  gen_tac >> `7w = n2w (2 ** 3 - 1) : word64` by simp [] >> pop_assum SUBST1_TAC >>
  rewrite_tac [WORD_AND_EXP_SUB1] >> simp [dimword_64] >>
  irule LESS_LESS_EQ_TRANS >> qexists_tac `8` >> simp []
QED
Theorem swap_bytes:
  !m a. swap (mem_dword m a) = ygx_bytes_word [m a; m (a + 1w); m (a + 2w); m (a + 3w);
    m (a + 4w); m (a + 5w); m (a + 6w); m (a + 7w)]
Proof
  rpt gen_tac >> simp_tac std_ss [swap_def, mem_dword_def, ygx_bytes_word_def, FOLDL] >> BBLAST_TAC
QED
Theorem take_eight:
  !(l:'a list) i. i + 8 <= LENGTH l ==> TAKE 8 (DROP i l) =
    [EL i l; EL (i + 1) l; EL (i + 2) l; EL (i + 3) l; EL (i + 4) l; EL (i + 5) l; EL (i + 6) l; EL (i + 7) l]
Proof
  rpt strip_tac >> irule LIST_EQ >> simp [] >> rpt strip_tac >>
  `x = 0 \/ x = 1 \/ x = 2 \/ x = 3 \/ x = 4 \/ x = 5 \/ x = 6 \/ x = 7` by decide_tac >>
  pop_assum SUBST_ALL_TAC >> simp [EL_TAKE, EL_DROP]
QED
Theorem swapped_load:
  !m b data i. ym_view m b data /\ i + 8 <= LENGTH data ==>
    swap (mem_dword m (b + n2w i)) = ygx_bytes_word (TAKE 8 (DROP i data))
Proof
  rewrite_tac [view_bytes] >> rpt strip_tac >>
  asm_simp_tac bool_ss [take_eight, swap_bytes, GSYM WORD_ADD_ASSOC, word_add_n2w] >>
  `!j. j < 8 ==> m (b + n2w (i + j)) = EL (i + j) data` by
    (rpt strip_tac >> `i + j < LENGTH data` by decide_tac >> metis_tac []) >>
  pop_assum (fn th => map_every (fn j => assume_tac (SIMP_RULE arith_ss [] (Q.SPEC j th)))
    [`0`, `1`, `2`, `3`, `4`, `5`, `6`, `7`]) >>
  asm_rewrite_tac []
QED
Theorem refill_keeps_window:
  !data r gap u off p word.
    window (stream data) r (w2n gap) u off p /\ p DIV 8 + 8 <= LENGTH data /\
    word = ygx_bytes_word (TAKE 8 (DROP (p DIV 8) data)) ==>
    window (stream data) r (w2n (refill_word gap word (n2w p))) 0 off p
Proof
  rpt strip_tac >> imp_res_tac window_refill >>
  `w2n (word:word64) = bits_value (stream data) (8 * (p DIV 8)) 64` by
    (mp_tac (Q.SPECL [`8`, `data`, `p DIV 8`] load_bits) >> asm_simp_tac arith_ss []) >>
  `p MOD 8 < 8 /\ 8 * (p DIV 8) + p MOD 8 = p` by
    (assume_tac (Q.SPEC `p` (MATCH_MP DIVISION (DECIDE ``0 < 8 : num``))) >> decide_tac) >>
  `w2n ((word << (p MOD 8)) >>> 9) = bits_value (stream data) p 55` by metis_tac [word_part] >>
  asm_rewrite_tac [refill_word_def, low_three, refill_value] >> metis_tac []
QED
val _ = export_theory();
