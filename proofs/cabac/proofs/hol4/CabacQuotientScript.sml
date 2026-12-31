open HolKernel Parse boolLib bossLib arithmeticTheory pairTheory CabacSpecTheory CabacBypassSpecTheory CabacBinsSpecTheory CabacAlgTheory;
val _ = new_theory "CabacQuotient";

Theorem one_quotient:
  !r q m b. m < r /\ b < 2 ==>
    (2 * (q * r + m) + b) DIV r = 2 * q + (if r <= 2 * m + b then 1 else 0) /\
    (2 * (q * r + m) + b) MOD r = (if r <= 2 * m + b then 2 * m + b - r else 2 * m + b)
Proof
  rpt gen_tac >> strip_tac >> Cases_on `r <= 2 * m + b` >> asm_rewrite_tac []
  >- (`2 * (q * r + m) + b = (2 * q + 1) * r + (2 * m + b - r)` by
        (rewrite_tac [LEFT_ADD_DISTRIB, RIGHT_ADD_DISTRIB, GSYM MULT_ASSOC, MULT_CLAUSES] >> decide_tac) >>
      `2 * m + b - r < r` by decide_tac >> pop_assum mp_tac >> pop_assum SUBST1_TAC >> strip_tac >>
      conj_tac >- (match_mp_tac DIV_MULT >> asm_rewrite_tac []) >> match_mp_tac MOD_MULT >> asm_rewrite_tac []) >>
  `2 * (q * r + m) + b = 2 * q * r + (2 * m + b)` by
    (rewrite_tac [LEFT_ADD_DISTRIB, GSYM MULT_ASSOC] >> decide_tac) >>
  `2 * m + b < r` by decide_tac >> pop_assum mp_tac >> pop_assum SUBST1_TAC >> strip_tac >> rewrite_tac [ADD_CLAUSES] >>
  conj_tac >- (match_mp_tac DIV_MULT >> asm_rewrite_tac []) >> match_mp_tac MOD_MULT >> asm_rewrite_tac []
QED
Theorem bypasses_divide:
  !n bits d. d.offset < d.range ==>
    decode_bypasses bits d n =
      ((d.offset * 2 ** n + bits_value bits d.position n) DIV d.range,
       <| range := d.range; offset := (d.offset * 2 ** n + bits_value bits d.position n) MOD d.range; position := d.position + n |>)
Proof
  Induct >> rpt strip_tac
  >- (`0 < d.range` by decide_tac >>
      simp [decode_bypasses_def, bits_value_def, LESS_DIV_EQ_ZERO, DB.fetch "CabacSpec" "decoder_component_equality"]) >>
  rewrite_tac [decode_bypasses_def] >> first_x_assum drule >> disch_then (qspec_then `bits` SUBST1_TAC) >>
  `0 < d.range` by decide_tac >>
  qabbrev_tac `t = d.offset * 2 ** n + bits_value bits d.position n` >> qabbrev_tac `b = bit_at bits (d.position + n)` >>
  `d.offset * 2 ** SUC n + bits_value bits d.position (SUC n) = 2 * t + b` by
    (qunabbrev_tac `t` >> qunabbrev_tac `b` >> rewrite_tac [bits_value_def, EXP, LEFT_ADD_DISTRIB] >>
     `d.offset * (2 * 2 ** n) = 2 * (d.offset * 2 ** n)` by simp_tac bool_ss [AC MULT_ASSOC MULT_COMM] >> decide_tac) >>
  `t MOD d.range < d.range /\ b < 2` by (qunabbrev_tac `b` >> asm_rewrite_tac [bit_at_bound] >> match_mp_tac MOD_LESS >> asm_rewrite_tac []) >>
  `t = t DIV d.range * d.range + t MOD d.range` by metis_tac [DIVISION] >>
  qspecl_then [`d.range`, `t DIV d.range`, `t MOD d.range`, `b`] mp_tac one_quotient >>
  qpat_x_assum `t = _` (fn th => asm_rewrite_tac [GSYM th]) >> strip_tac >>
  asm_simp_tac (srw_ss()) [LET_THM, decode_bypass_def] >> COND_CASES_TAC >> simp []
QED
Theorem bits_scaled:
  !off r n bits p. off < r ==> off * 2 ** n + bits_value bits p n < r * 2 ** n
Proof
  rpt strip_tac >> assume_tac (Q.SPECL [`n`, `bits`, `p`] bits_value_bound) >>
  `(off + 1) * 2 ** n <= r * 2 ** n` by (rewrite_tac [LE_MULT_RCANCEL] >> decide_tac) >>
  pop_assum mp_tac >> rewrite_tac [RIGHT_ADD_DISTRIB, MULT_CLAUSES] >> decide_tac
QED
val _ = export_theory();
