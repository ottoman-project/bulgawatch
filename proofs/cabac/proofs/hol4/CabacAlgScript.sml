(* Our reader keeps up to 55 bits of input beside the offset, and stores the complement
   gap = range * 2^55 - 1 - (offset and lookahead). This theory shows over natural numbers
   that comparing, subtracting and shifting `gap` performs the standard's steps. *)
open HolKernel Parse boolLib bossLib arithmeticTheory listTheory;
open CabacSpecTheory;
val _ = new_theory "CabacAlg";

Definition bits_value_def:
  (bits_value bits p 0 = 0) /\
  (bits_value bits p (SUC n) = 2 * bits_value bits p n + bit_at bits (p + n))
End

(* `used` of the 55 lookahead bits have been shifted out. The low bits of the window are
   then arbitrary, so only the part above them is compared with the input. *)
Definition window_def:
  window bits range gap used offset position <=>
    gap < range * 2 ** 55 /\ used <= 55 /\
    (range * 2 ** 55 - 1 - gap) DIV 2 ** used =
      offset * 2 ** (55 - used) + bits_value bits position (55 - used)
End

Theorem bit_at_bound:
  !bits p. bit_at bits p < 2
Proof
  rw [bit_at_def]
QED
Theorem bits_value_bound:
  !n bits p. bits_value bits p n < 2 ** n
Proof
  Induct >- simp [bits_value_def] >>
  rpt gen_tac >> REWRITE_TAC [bits_value_def, EXP] >>
  assume_tac (Q.SPECL [`bits`, `p + n`] bit_at_bound) >>
  first_x_assum (qspecl_then [`bits`, `p`] assume_tac) >>
  qabbrev_tac `m = 2 ** n` >> decide_tac
QED
Theorem bits_value_add:
  !n m bits p. bits_value bits p (m + n) =
    bits_value bits p m * 2 ** n + bits_value bits (p + m) n
Proof
  Induct >> rw [bits_value_def] >>
  `m + SUC n = SUC (m + n)` by decide_tac >>
  simp [bits_value_def, EXP, LEFT_ADD_DISTRIB]
QED
Theorem bits_value_first:
  !n bits p. bits_value bits p (SUC n) =
    bit_at bits p * 2 ** n + bits_value bits (p + 1) n
Proof
  rpt gen_tac >> `SUC n = 1 + n` by decide_tac >> pop_assum SUBST1_TAC >>
  REWRITE_TAC [bits_value_add] >> REWRITE_TAC [ONE, bits_value_def] >> simp []
QED

Theorem renorm_steps:
  !n bits d. 256 <= d.range * 2 ** n /\ d.range * 2 ** n < 512 ==>
    renorm bits d = <| range := d.range * 2 ** n;
                       offset := d.offset * 2 ** n + bits_value bits d.position n;
                       position := d.position + n |>
Proof
  Induct >> rpt gen_tac >> Cases_on `d` >> rename1 `decoder r off p`
  >- (simp [] >> strip_tac >> ONCE_REWRITE_TAC [renorm_def] >>
      simp [bits_value_def, DB.fetch "CabacSpec" "decoder_component_equality"]) >>
  simp [EXP] >> strip_tac >>
  `r * 2 ** n < 256 /\ 128 <= r * 2 ** n` by decide_tac >>
  `r <= r * 2 ** n` by
    (`?k. 2 ** n = SUC k` by
       (qexists_tac `2 ** n - 1` >> `0 < 2 ** n` by simp [] >> decide_tac) >>
     asm_simp_tac bool_ss [MULT_CLAUSES, LESS_EQ_ADD]) >>
  `0 < r` by (Cases_on `r` >> fs []) >>
  ONCE_REWRITE_TAC [renorm_def] >> simp [] >>
  first_x_assum (qspecl_then [`bits`, `<| range := 2 * r;
    offset := 2 * off + bit_at bits p; position := p + 1 |>`] mp_tac) >>
  simp [bits_value_first, LEFT_ADD_DISTRIB, ADD1]
QED

Theorem unit_offset:
  !v a b off t. 0 < a /\ 0 < b /\ t < b /\ v DIV a = off * b + t ==> v DIV (a * b) = off
Proof
  rpt strip_tac >> asm_simp_tac bool_ss [GSYM DIV_DIV_DIV_MULT] >> irule DIV_MULT >> simp []
QED
Theorem unit_compare:
  !k r g l. 0 < k /\ g < r * k /\ l <= r ==>
    (g < l * k <=> r - l <= (r * k - 1 - g) DIV k)
Proof
  rpt strip_tac >> asm_simp_tac bool_ss [X_LE_DIV] >>
  `?d. r = l + d` by (qexists_tac `r - l` >> decide_tac) >> rw [RIGHT_ADD_DISTRIB] >>
  fs [RIGHT_ADD_DISTRIB]
QED
Theorem unit_lps:
  !a b r l g off t. 0 < a /\ 0 < b /\ l <= r /\ r - l <= off /\ g < l * (a * b) /\
    (r * (a * b) - 1 - g) DIV a = off * b + t ==>
    (l * (a * b) - 1 - g) DIV a = (off - (r - l)) * b + t
Proof
  rpt strip_tac >>
  `?d. r = l + d` by (qexists_tac `r - l` >> decide_tac) >>
  `?e. off = d + e` by (qexists_tac `off - d` >> decide_tac) >>
  `(r * (a * b) - 1 - g) = (d * b) * a + (l * (a * b) - 1 - g)` by
    (`(l + d) * (a * b) = l * (a * b) + d * b * a` by
       (rewrite_tac [RIGHT_ADD_DISTRIB] >> simp_tac bool_ss [AC MULT_ASSOC MULT_COMM]) >>
     asm_rewrite_tac [] >> decide_tac) >>
  `(d * b * a + (l * (a * b) - 1 - g)) DIV a = d * b + (l * (a * b) - 1 - g) DIV a` by
    simp [ADD_DIV_ADD_DIV] >>
  `d + e - (l + d - l) = e` by decide_tac >>
  `d * b + (l * (a * b) - 1 - g) DIV a = (d + e) * b + t` by metis_tac [] >>
  pop_assum mp_tac >> rw [RIGHT_ADD_DISTRIB]
QED
Theorem unit_shift:
  !a m k r g. 0 < a /\ 0 < m /\ g < r * k ==>
    ((r * m) * k - 1 - g * m) DIV (a * m) = (r * k - 1 - g) DIV a
Proof
  rpt strip_tac >>
  `?v. r * k = g + 1 + v` by (qexists_tac `r * k - (g + 1)` >> decide_tac) >>
  `(r * m) * k = (r * k) * m` by simp_tac bool_ss [AC MULT_ASSOC MULT_COMM] >>
  `(g + 1 + v) * m - 1 - g * m = v * m + (m - 1)` by
    (rewrite_tac [RIGHT_ADD_DISTRIB, MULT_CLAUSES] >> decide_tac) >>
  `g + 1 + v - 1 - g = v` by decide_tac >>
  `(v * m + (m - 1)) DIV m = v` by (irule DIV_MULT >> decide_tac) >>
  asm_rewrite_tac [] >> once_rewrite_tac [MULT_COMM] >>
  asm_simp_tac bool_ss [GSYM DIV_DIV_DIV_MULT] >> metis_tac [MULT_COMM]
QED

val unit_split = prove (``!u:num. u <= 55 ==> 2 ** 55 = 2 ** u * 2 ** (55 - u)``,
  rpt strip_tac >> REWRITE_TAC [GSYM EXP_ADD] >> AP_TERM_TAC >> decide_tac);
val two_pos = prove (``!n:num. 0 < 2 ** n``, simp []);

Theorem window_offset:
  !bits r g u off p. window bits r g u off p ==> (r * 2 ** 55 - 1 - g) DIV 2 ** 55 = off
Proof
  rewrite_tac [window_def] >> rpt strip_tac >>
  drule unit_split >> strip_tac >>
  `(r * 2 ** 55 - 1 - g) DIV (2 ** u * 2 ** (55 - u)) = off` by
    metis_tac [unit_offset, two_pos, bits_value_bound] >>
  metis_tac []
QED

Theorem window_compare:
  !bits r g u off p lps. window bits r g u off p /\ lps <= r ==>
    (g < lps * 2 ** 55 <=> r - lps <= off)
Proof
  rpt strip_tac >> imp_res_tac window_offset >>
  `g < r * 2 ** 55` by metis_tac [window_def] >>
  metis_tac [unit_compare, two_pos]
QED

Theorem window_mps:
  !bits r g u off p lps. window bits r g u off p /\ lps <= r /\ lps * 2 ** 55 <= g ==>
    window bits (r - lps) (g - lps * 2 ** 55) u off p
Proof
  rewrite_tac [window_def] >> qabbrev_tac `k = 2 ** 55` >> rpt strip_tac
  >- (rewrite_tac [RIGHT_SUB_DISTRIB] >> decide_tac)
  >- first_assum ACCEPT_TAC >>
  `(r - lps) * k - 1 - (g - lps * k) = r * k - 1 - g` by
    (rewrite_tac [RIGHT_SUB_DISTRIB] >> decide_tac) >>
  asm_rewrite_tac []
QED

Theorem window_lps:
  !bits r g u off p lps. window bits r g u off p /\ lps <= r /\ g < lps * 2 ** 55 ==>
    window bits lps g u (off - (r - lps)) p
Proof
  rpt strip_tac >>
  `r - lps <= off` by metis_tac [window_compare] >>
  qpat_x_assum `window _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [window_def]) >>
  rewrite_tac [window_def] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  drule unit_split >> strip_tac >>
  pop_assum (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th]) >> REWRITE_TAC [th]) >>
  irule unit_lps >> asm_rewrite_tac [two_pos] >> qexists_tac `r` >> asm_rewrite_tac []
QED

Theorem window_shift:
  !bits r g u off p n. window bits r g u off p /\ u + n <= 55 ==>
    window bits (r * 2 ** n) (g * 2 ** n) (u + n) (off * 2 ** n + bits_value bits p n) (p + n)
Proof
  rewrite_tac [window_def] >> rpt strip_tac
  >- (`g * 2 ** n < (r * 2 ** 55) * 2 ** n` by
        asm_simp_tac bool_ss [LT_MULT_RCANCEL, two_pos] >>
      metis_tac [MULT_ASSOC, MULT_COMM])
  >- first_assum ACCEPT_TAC >>
  `((r * 2 ** n) * 2 ** 55 - 1 - g * 2 ** n) DIV (2 ** u * 2 ** n) =
     (r * 2 ** 55 - 1 - g) DIV 2 ** u` by (irule unit_shift >> asm_rewrite_tac [two_pos]) >>
  rewrite_tac [EXP_ADD] >> asm_rewrite_tac [] >>
  `55 - u = n + (55 - (u + n))` by decide_tac >>
  `bits_value bits p (55 - u) =
     bits_value bits p n * 2 ** (55 - (u + n)) + bits_value bits (p + n) (55 - (u + n))` by
    metis_tac [bits_value_add] >>
  `2 ** (55 - u) = 2 ** n * 2 ** (55 - (u + n))` by metis_tac [EXP_ADD] >>
  asm_rewrite_tac [RIGHT_ADD_DISTRIB, MULT_ASSOC, ADD_ASSOC]
QED

Theorem window_refill:
  !bits r g u off p. window bits r g u off p ==>
    window bits r (g DIV 2 ** 55 * 2 ** 55 + (2 ** 55 - 1 - bits_value bits p 55)) 0 off p
Proof
  rpt strip_tac >> imp_res_tac window_offset >>
  qpat_x_assum `window _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [window_def]) >>
  `bits_value bits p 55 < 2 ** 55` by rewrite_tac [bits_value_bound] >>
  rewrite_tac [window_def, SUB_0, EXP, DIV_1] >>
  `0 < 2 ** 55` by rewrite_tac [two_pos] >>
  qabbrev_tac `k = 2 ** 55` >> qabbrev_tac `v = bits_value bits p 55` >>
  qpat_x_assum `Abbrev (k = _)` kall_tac >> qpat_x_assum `Abbrev (v = _)` kall_tac >>
  qabbrev_tac `h = g DIV k` >>
  `g = h * k + g MOD k /\ g MOD k < k` by metis_tac [DIVISION] >>
  `h < r` by (simp_tac bool_ss [Abbr `h`] >> asm_simp_tac bool_ss [DIV_LT_X]) >>
  `?d. r = h + 1 + d` by (qexists_tac `r - h - 1` >> decide_tac) >>
  `r * k = h * k + k + d * k` by (asm_rewrite_tac [RIGHT_ADD_DISTRIB, MULT_CLAUSES]) >>
  `(r * k - 1 - g) DIV k = d` by
    (irule DIV_UNIQUE >> qexists_tac `k - 1 - g MOD k` >> decide_tac) >>
  `off = d` by metis_tac [] >> asm_rewrite_tac [] >> decide_tac
QED
val _ = export_theory();
