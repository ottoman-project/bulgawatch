open HolKernel Parse boolLib bossLib arithmeticTheory;
open CabacSpecTheory CabacAlgTheory;
val _ = new_theory "CabacCache";

Definition cached_def:
  cached bits v k off p <=> k <= 32 /\ v DIV 2 ** (32 - k) = off * 2 ** k + bits_value bits p k
End
Theorem powers:
  !k. k <= 32 ==> 2 ** 32 = 2 ** (32 - k) * 2 ** k
Proof
  rpt strip_tac >> rewrite_tac [GSYM EXP_ADD] >> AP_TERM_TAC >> decide_tac
QED
Theorem two_positive:
  !n. 0 < 2 ** n
Proof
  simp []
QED
Theorem DIV_MULT_SAME:
  !v a. 0 < a ==> v DIV a = (2 * v) DIV (2 * a)
Proof
  rpt strip_tac >> `0 < 2n` by decide_tac >>
  qspecl_then [`2`, `a`] mp_tac DIV_DIV_DIV_MULT >> asm_rewrite_tac [] >>
  disch_then (qspec_then `2 * v` (fn th => rewrite_tac [GSYM th])) >>
  once_rewrite_tac [MULT_COMM] >> asm_simp_tac bool_ss [MULT_DIV]
QED
Theorem take_units:
  !v a q. 0 < a ==> (v - q * a) DIV a = v DIV a - q
Proof
  rpt strip_tac >> Cases_on `a * q <= v`
  >- (once_rewrite_tac [MULT_COMM] >> match_mp_tac DIV_SUB >> asm_rewrite_tac []) >>
  `v < q * a` by (pop_assum mp_tac >> simp_tac bool_ss [NOT_LESS_EQUAL, AC MULT_ASSOC MULT_COMM]) >>
  `v DIV a < q` by asm_simp_tac bool_ss [DIV_LT_X] >>
  `v - q * a = 0 /\ v DIV a - q = 0` by decide_tac >> asm_rewrite_tac [] >> asm_simp_tac bool_ss [ZERO_DIV]
QED
Theorem cached_offset:
  !bits v k off p. cached bits v k off p ==> v DIV 2 ** 32 = off
Proof
  rewrite_tac [cached_def] >> rpt strip_tac >> drule powers >> disch_then SUBST1_TAC >>
  match_mp_tac unit_offset >> qexists_tac `bits_value bits p k` >>
  asm_rewrite_tac [two_positive, bits_value_bound]
QED
Theorem cached_compare:
  !bits v k off p r. cached bits v k off p ==> (v < r * 2 ** 32 <=> off < r)
Proof
  rpt strip_tac >> drule cached_offset >> disch_then (fn th => rewrite_tac [GSYM th]) >>
  rewrite_tac [MATCH_MP DIV_LT_X (Q.SPEC `32` two_positive)]
QED
Theorem cached_shift:
  !bits v k off p. cached bits v (SUC k) off p ==> cached bits (2 * v) k (2 * off + bit_at bits p) (p + 1)
Proof
  rewrite_tac [cached_def, bits_value_first] >> rpt strip_tac >- decide_tac >>
  `32 - k = SUC (32 - SUC k)` by decide_tac >>
  `(2 * v) DIV 2 ** (32 - k) = v DIV 2 ** (32 - SUC k)` by
    (pop_assum SUBST1_TAC >> rewrite_tac [EXP] >>
     match_mp_tac (GSYM (SPEC_ALL DIV_MULT_SAME)) >> rewrite_tac [two_positive]) >>
  asm_rewrite_tac [EXP] >> qabbrev_tac `t = 2 ** k` >> simp_tac bool_ss [RIGHT_ADD_DISTRIB, ADD_ASSOC] >>
  simp_tac bool_ss [AC MULT_ASSOC MULT_COMM]
QED
Theorem cached_sub:
  !bits v k off p r. cached bits v k off p /\ r <= off ==> cached bits (v - r * 2 ** 32) k (off - r) p
Proof
  rpt strip_tac >> imp_res_tac cached_offset >> qpat_x_assum `cached _ _ _ _ _` mp_tac >>
  rewrite_tac [cached_def] >> rpt strip_tac >- first_assum ACCEPT_TAC >>
  `r * 2 ** 32 = (r * 2 ** k) * 2 ** (32 - k)` by
    (drule powers >> disch_then SUBST1_TAC >> simp_tac bool_ss [AC MULT_ASSOC MULT_COMM]) >>
  pop_assum SUBST1_TAC >>
  `r * 2 ** k <= off * 2 ** k` by asm_simp_tac bool_ss [LE_MULT_RCANCEL] >>
  `(v - (r * 2 ** k) * 2 ** (32 - k)) DIV 2 ** (32 - k) = v DIV 2 ** (32 - k) - r * 2 ** k` by
    (match_mp_tac take_units >> rewrite_tac [two_positive]) >>
  asm_rewrite_tac [RIGHT_SUB_DISTRIB] >> decide_tac
QED
Theorem cached_fill:
  !bits v low k off p. v DIV 2 ** 32 = off /\ k <= 32 /\ low < 2 ** 32 /\ low DIV 2 ** (32 - k) = bits_value bits p k ==>
    cached bits (off * 2 ** 32 + low) k off p
Proof
  rewrite_tac [cached_def] >> rpt strip_tac >- first_assum ACCEPT_TAC >>
  `off * 2 ** 32 = (off * 2 ** k) * 2 ** (32 - k)` by
    (drule powers >> disch_then SUBST1_TAC >> simp_tac bool_ss [AC MULT_ASSOC MULT_COMM]) >>
  pop_assum SUBST1_TAC >> asm_simp_tac bool_ss [ADD_DIV_ADD_DIV, two_positive]
QED
Theorem shifted_bytes:
  !bits q n s. n <= 4 /\ s <= 8 * n ==>
    ((bits_value bits q (8 * n) * 2 ** (32 - 8 * n)) * 2 ** s) MOD 2 ** 32 DIV 2 ** (32 - (8 * n - s)) =
    bits_value bits (q + s) (8 * n - s)
Proof
  rpt strip_tac >> qabbrev_tac `k = 8 * n - s` >>
  `8 * n = s + k /\ 32 - k = (32 - 8 * n) + s /\ k <= 32` by (qunabbrev_tac `k` >> decide_tac) >>
  `(bits_value bits q (8 * n) * 2 ** (32 - 8 * n)) * 2 ** s =
     bits_value bits q s * 2 ** 32 + bits_value bits (q + s) k * 2 ** (32 - k)` by
    (drule powers >> disch_then SUBST1_TAC >> qpat_x_assum `32 - k = _` SUBST1_TAC >>
     qpat_x_assum `8 * n = _` (fn th => rewrite_tac [th]) >>
     rewrite_tac [bits_value_add, EXP_ADD, RIGHT_ADD_DISTRIB] >> simp_tac bool_ss [AC MULT_ASSOC MULT_COMM]) >>
  pop_assum SUBST1_TAC >>
  `bits_value bits (q + s) k * 2 ** (32 - k) < 2 ** 32` by
    (`bits_value bits (q + s) k * 2 ** (32 - k) < 2 ** k * 2 ** (32 - k)` by
       rewrite_tac [LT_MULT_RCANCEL, two_positive, bits_value_bound] >>
     metis_tac [powers, MULT_COMM]) >>
  drule MOD_MULT >> disch_then (fn th => rewrite_tac [th]) >>
  match_mp_tac MULT_DIV >> rewrite_tac [two_positive]
QED
val _ = export_theory();
