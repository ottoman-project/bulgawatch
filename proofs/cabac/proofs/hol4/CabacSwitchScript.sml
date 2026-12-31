(* The engine keeps the offset, the residual reader its distance from the top of the range. Both keep the next bits of
   the input below it. This theory shows over natural numbers that changing from one form to the other keeps the decoder. *)
open HolKernel Parse boolLib bossLib arithmeticTheory CabacSpecTheory CabacAlgTheory CabacCacheTheory;
val _ = new_theory "CabacSwitch";

Theorem window_enter:
  !bits r off p. off < r ==> window bits r ((r - 1 - off) * 2 ** 55) 55 off p
Proof
  rpt strip_tac >> rewrite_tac [window_def, SUB_EQUAL_0, EXP, bits_value_def, MULT_CLAUSES, ADD_CLAUSES, LESS_EQ_REFL] >>
  `0 < 2 ** 55` by rewrite_tac [two_positive] >> qabbrev_tac `k = 2 ** 55` >> qpat_x_assum `Abbrev _` kall_tac >>
  `?d. r = off + 1 + d` by (qexists_tac `r - off - 1` >> decide_tac) >>
  `r - 1 - off = d` by decide_tac >> asm_rewrite_tac [] >>
  `(off + 1 + d) * k = off * k + k + d * k` by rewrite_tac [RIGHT_ADD_DISTRIB, MULT_CLAUSES] >> asm_rewrite_tac [] >>
  conj_tac >- decide_tac >>
  `off * k + k + d * k - 1 - d * k = off * k + (k - 1)` by decide_tac >> asm_rewrite_tac [] >>
  match_mp_tac DIV_MULT >> decide_tac
QED
Theorem window_leave:
  !bits r g u off p k. window bits r g u off p /\ k <= 32 /\ k + u <= 55 ==> cached bits ((r * 2 ** 55 - 1 - g) DIV 2 ** 23) k off p
Proof
  rewrite_tac [window_def, cached_def] >> rpt strip_tac >- first_assum ACCEPT_TAC >>
  qabbrev_tac `v = r * 2 ** 55 - 1 - g` >>
  `v DIV 2 ** 23 DIV 2 ** (32 - k) = v DIV 2 ** u DIV 2 ** (55 - u - k)` by
    (asm_simp_tac bool_ss [DIV_DIV_DIV_MULT, two_positive, GSYM EXP_ADD] >> AP_TERM_TAC >> AP_TERM_TAC >> decide_tac) >>
  asm_rewrite_tac [] >> `55 - u = k + (55 - u - k)` by decide_tac >>
  qabbrev_tac `m = 55 - u - k` >> qpat_x_assum `Abbrev (m = _)` kall_tac >> asm_rewrite_tac [bits_value_add, EXP_ADD] >>
  `off * (2 ** k * 2 ** m) + (bits_value bits p k * 2 ** m + bits_value bits (p + k) m) =
   (off * 2 ** k + bits_value bits p k) * 2 ** m + bits_value bits (p + k) m` by rewrite_tac [RIGHT_ADD_DISTRIB, MULT_ASSOC, ADD_ASSOC] >>
  asm_rewrite_tac [] >> match_mp_tac DIV_MULT >> rewrite_tac [bits_value_bound]
QED
val _ = export_theory();
