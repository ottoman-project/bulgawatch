open HolKernel Parse boolLib bossLib arithmeticTheory listTheory wordsTheory wordsLib blastLib;
open logrootTheory bitTheory CabacSpecTheory CabacAlgTheory;
val _ = new_theory "CabacStep";


Definition context_byte_def:
  context_byte c : word8 = n2w (2 * c.pStateIdx + c.valMPS)
End
Definition lps_of_def:
  lps_of c q = EL q (EL c.pStateIdx range_tab_lps)
End
Definition after_mps_def:
  after_mps c = <| pStateIdx := trans_idx_mps c.pStateIdx; valMPS := c.valMPS |>
End
Definition after_lps_def:
  after_lps c = <| pStateIdx := EL c.pStateIdx trans_idx_lps;
                   valMPS := if c.pStateIdx = 0 then 1 - c.valMPS else c.valMPS |>
End

Definition row_for_def:
  row_for (model:word64) c <=>
    c.pStateIdx < 64 /\ c.valMPS < 2 /\
    (!q. q < 4 ==>
       word_ror model (8 * q) && 0x7f80000000000000w = n2w (lps_of c q * 2 ** 55)) /\
    w2w (word_ror model 23) = context_byte (after_mps c) /\
    (word_bit 16 (word_ror model 23) <=> c.valMPS = 1) /\
    w2w (word_ror model 31) = context_byte (after_lps c) /\
    (word_bit 16 (word_ror model 31) <=> c.valMPS = 0)
End

Definition decode_word_def:
  decode_word (range:word64) (gap:word64) (model:word64) =
    let cut = word_ror model (w2n ((range >>> 58) && 24w)) && 0x7f80000000000000w;
        narrowed = if cut <=+ gap then range - cut else cut;
        rest = if cut <=+ gap then gap - cut else gap;
        n = 63 - LOG2 (w2n narrowed)
    in
      (narrowed << n, rest << n, n, word_ror model (if cut <=+ gap then 23 else 31))
End

Theorem lps_bounds:
  !c q. c.pStateIdx < 64 /\ q < 4 ==> 2 <= lps_of c q /\ lps_of c q <= 240
Proof
  rpt gen_tac >> strip_tac >>
  `LENGTH range_tab_lps = 64 /\
   EVERY (\r. LENGTH r = 4 /\ EVERY (\x. 2 <= x /\ x <= 240) r) range_tab_lps` by EVAL_TAC >>
  pop_assum mp_tac >> simp_tac bool_ss [EVERY_EL, lps_of_def] >>
  disch_then (qspec_then `c.pStateIdx` mp_tac) >> asm_simp_tac bool_ss []
QED

Theorem less_scaled:
  !a b. a < b ==> a * 2 ** 55 < b * 2 ** 55 : num
Proof
  simp []
QED

Theorem two_bits:
  !x:word64. w2n (x && 3w << 3) = 8 * ((w2n x DIV 8) MOD 4)
Proof
  gen_tac >>
  `x && 3w << 3 = ((x >>> 3) && 3w) << 3` by BBLAST_TAC >> pop_assum SUBST1_TAC >>
  `3w = n2w (2 ** 2 - 1) : word64` by simp [] >> pop_assum SUBST1_TAC >>
  `(w2n x DIV 8) MOD 4 < 4` by simp [] >>
  `x >>> 3 = n2w (w2n x DIV 2 ** 3)` by rewrite_tac [GSYM w2n_lsr, n2w_w2n] >>
  pop_assum SUBST1_TAC >>
  rewrite_tac [WORD_AND_EXP_SUB1, w2n_lsr, WORD_MUL_LSL, word_mul_n2w] >>
  asm_simp_tac arith_ss [w2n_n2w, dimword_64]
QED
Theorem slot_value:
  !range r. w2n range = r * 2 ** 55 /\ r < 512 ==>
    w2n ((range >>> 58) && 24w : word64) = 8 * ((r DIV 64) MOD 4)
Proof
  rpt strip_tac >>
  `range = n2w (r * 2 ** 55)` by metis_tac [n2w_w2n] >>
  pop_assum SUBST1_TAC >>
  `24w:word64 = 3w << 3` by EVAL_TAC >> pop_assum SUBST1_TAC >>
  `(n2w (r * 2 ** 55):word64) >>> 58 = n2w (r DIV 8)` by
    (`r * 2 ** 55 < 512 * 2 ** 55` by (irule less_scaled >> simp []) >>
     simp_tac bool_ss [GSYM w2n_11, w2n_lsr, w2n_n2w, dimword_64] >>
     `r * 2 ** 55 < 18446744073709551616` by fs [] >>
     `2 ** 58 = 2 ** 55 * 8 : num` by EVAL_TAC >>
     `r DIV 8 < 18446744073709551616` by
       (irule LESS_EQ_LESS_TRANS >> qexists_tac `r` >> simp [DIV_LESS_EQ]) >>
     asm_simp_tac bool_ss [LESS_MOD] >>
     simp_tac bool_ss [GSYM DIV_DIV_DIV_MULT, DECIDE ``0 < 8``, ZERO_LT_EXP, DECIDE ``0 < 2``,
       MULT_DIV]) >>
  pop_assum SUBST1_TAC >>
  `r DIV 8 < 18446744073709551616` by
    (irule LESS_EQ_LESS_TRANS >> qexists_tac `r` >> simp [DIV_LESS_EQ]) >>
  asm_simp_tac bool_ss [two_bits, w2n_n2w, dimword_64, LESS_MOD] >>
  simp_tac arith_ss [DIV_DIV_DIV_MULT]
QED

(* CLZ of an aligned nonzero range gives the number of doublings that reach 256. *)
Theorem shift_value:
  !x. 2 <= x /\ x < 512 ==>
    let n = 63 - LOG2 (x * 2 ** 55) in
      n <= 7 /\ 256 <= x * 2 ** n /\ x * 2 ** n < 512
Proof
  rpt strip_tac >>
  `0 < x` by decide_tac >>
  `LOG2 (x * 2 ** 55) = 55 + LOG2 x` by
    (rewrite_tac [LOG2_def] >> `x * 2 ** 55 = 2 ** 55 * x` by simp_tac bool_ss [MULT_COMM] >>
     pop_assum SUBST1_TAC >> irule LOG_EXP >> asm_rewrite_tac [] >> decide_tac) >>
  `2 ** LOG2 x <= x /\ x < 2 ** SUC (LOG2 x)` by
    (rewrite_tac [LOG2_def] >> irule LOG >> asm_rewrite_tac [] >> decide_tac) >>
  asm_rewrite_tac [LET_THM] >> BETA_TAC >>
  qabbrev_tac `k = LOG2 x` >> pop_assum kall_tac >>
  `k < 9` by
    (CCONTR_TAC >> `2 ** 9 <= 2 ** k` by
       (irule EXP_BASE_LEQ_MONO_IMP >> decide_tac) >>
     `2 ** 9 = 512` by EVAL_TAC >> decide_tac) >>
  `k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7 \/ k = 8` by decide_tac >>
  pop_assum SUBST_ALL_TAC >> full_simp_tac arith_ss []
QED

Theorem shifted_value:
  !(w:word64) n. w2n w * 2 ** n < 2 ** 64 ==> w2n (w << n) = w2n w * 2 ** n
Proof
  rpt strip_tac >> Cases_on `w2n w = 0`
  >- (`w = 0w` by metis_tac [w2n_eq_0] >> simp []) >>
  `n < 64` by
    (CCONTR_TAC >>
     `2 ** 64 <= 2 ** n` by
       (irule (DECIDE ``a = b \/ a < b ==> a <= b : num``) >>
        simp_tac bool_ss [EXP_BASE_INJECTIVE, EXP_BASE_LT_MONO, DECIDE ``1 < 2``] >> decide_tac) >>
     `1 * 2 ** n <= w2n w * 2 ** n` by (rewrite_tac [LE_MULT_RCANCEL] >> decide_tac) >>
     qabbrev_tac `m = 2 ** n` >> qabbrev_tac `z = w2n w * m` >> fs []) >>
  `w << n = n2w (w2n w * 2 ** n)` by
    (CONV_TAC (LAND_CONV (LAND_CONV (REWR_CONV (GSYM n2w_w2n)))) >>
     asm_simp_tac bool_ss [word_lsl_n2w, dimindex_64] >>
     `~(63 < n)` by decide_tac >> simp []) >>
  pop_assum SUBST1_TAC >> simp_tac bool_ss [w2n_n2w, dimword_64] >>
  irule LESS_MOD >> fs [Excl "EXP"]
QED

Theorem finish_step:
  !bits x (narrowed:word64) (rest:word64) u off p.
    2 <= x /\ x < 512 /\ w2n narrowed = x * 2 ** 55 /\
    window bits x (w2n rest) u off p /\ u + 7 <= 55 ==>
    let n = 63 - LOG2 (w2n narrowed);
        d = renorm bits <| range := x; offset := off; position := p |> in
      n <= 7 /\ w2n (narrowed << n) = d.range * 2 ** 55 /\ 256 <= d.range /\ d.range < 512 /\
      window bits d.range (w2n (rest << n)) (u + n) d.offset d.position /\ d.position = p + n
Proof
  rpt strip_tac >> imp_res_tac (SIMP_RULE bool_ss [LET_THM] shift_value) >>
  asm_simp_tac bool_ss [LET_THM] >>
  qabbrev_tac `n = 63 - LOG2 (x * 2 ** 55)` >>
  `renorm bits <| range := x; offset := off; position := p |> =
     <| range := x * 2 ** n; offset := off * 2 ** n + bits_value bits p n; position := p + n |>` by
    (qspecl_then [`n`, `bits`, `<| range := x; offset := off; position := p |>`] mp_tac renorm_steps >>
     simp []) >>
  `x * 2 ** 55 * 2 ** n = x * 2 ** n * 2 ** 55` by simp_tac bool_ss [AC MULT_ASSOC MULT_COMM] >>
  `x * 2 ** n * 2 ** 55 < 512 * 2 ** 55` by metis_tac [less_scaled] >>
  `512 * 2 ** 55 = 2 ** 64 : num` by EVAL_TAC >>
  `w2n (narrowed << n) = x * 2 ** n * 2 ** 55` by
    (`w2n narrowed * 2 ** n < 2 ** 64` by metis_tac [] >> metis_tac [shifted_value]) >>
  `w2n rest < x * 2 ** 55` by metis_tac [window_def] >>
  `w2n rest * 2 ** n < x * 2 ** 55 * 2 ** n` by
    asm_simp_tac bool_ss [LT_MULT_RCANCEL, ZERO_LT_EXP, DECIDE ``0 < 2``] >>
  `w2n (rest << n) = w2n rest * 2 ** n` by metis_tac [shifted_value, LESS_TRANS] >>
  asm_simp_tac (srw_ss()) [Excl "EXP"] >>
  metis_tac [window_shift, DECIDE ``n <= 7 /\ u + 7 <= 55 ==> u + n <= 55``]
QED

Theorem decode_word_correct:
  !bits d c range gap model u.
    row_for model c /\ w2n range = d.range * 2 ** 55 /\ 256 <= d.range /\ d.range < 512 /\
    window bits d.range (w2n gap) u d.offset d.position /\ u + 7 <= 55 ==>
    let (bin, d1, c1) = decode_decision bits d c;
        (range1, gap1, n, picked) = decode_word range gap model in
      n <= 7 /\ w2n range1 = d1.range * 2 ** 55 /\ 256 <= d1.range /\ d1.range < 512 /\
      window bits d1.range (w2n gap1) (u + n) d1.offset d1.position /\ d1.position = d.position + n /\
      w2w picked = context_byte c1 /\ (word_bit 16 picked <=> bin = 1) /\ bin < 2
Proof
  rpt strip_tac >>
  qabbrev_tac `q = (d.range DIV 64) MOD 4` >>
  `q < 4` by simp [Abbr `q`] >>
  qpat_x_assum `row_for _ _` (strip_assume_tac o REWRITE_RULE [row_for_def]) >>
  `2 <= lps_of c q /\ lps_of c q <= 240` by metis_tac [lps_bounds] >>
  qabbrev_tac `lps = lps_of c q` >>
  `word_ror model (w2n ((range >>> 58) && 24w)) && 0x7f80000000000000w = n2w (lps * 2 ** 55)` by
    metis_tac [slot_value] >>
  qabbrev_tac `cut = n2w (lps * 2 ** 55) : word64` >>
  `w2n cut = lps * 2 ** 55` by
    (`lps * 2 ** 55 < 512 * 2 ** 55` by (irule less_scaled >> decide_tac) >>
     simp_tac bool_ss [Abbr `cut`, w2n_n2w, dimword_64] >> irule LESS_MOD >> fs []) >>
  `lps <= d.range` by decide_tac >>
  `cut <=+ gap <=> d.range - lps > d.offset` by
    (rewrite_tac [WORD_LS] >> imp_res_tac window_compare >>
     asm_rewrite_tac [] >> decide_tac) >>
  `EL q (EL c.pStateIdx range_tab_lps) = lps` by simp [Abbr `lps`, lps_of_def] >>
  asm_simp_tac bool_ss [decode_decision_def, decode_word_def, LET_THM] >>
  Cases_on `d.range - lps > d.offset` >> asm_rewrite_tac []
  >- (`~(d.range - lps <= d.offset)` by decide_tac >>
      `lps * 2 ** 55 <= w2n gap` by metis_tac [WORD_LS] >>
      `cut <=+ range` by (asm_rewrite_tac [WORD_LS] >> simp []) >>
      `w2n (range - cut) = (d.range - lps) * 2 ** 55` by
        (asm_simp_tac bool_ss [word_sub_w2n, RIGHT_SUB_DISTRIB]) >>
      `w2n (gap - cut) = w2n gap - lps * 2 ** 55` by asm_simp_tac bool_ss [word_sub_w2n] >>
      `window bits (d.range - lps) (w2n (gap - cut)) u d.offset d.position` by
        metis_tac [window_mps] >>
      `2 <= d.range - lps /\ d.range - lps < 512` by decide_tac >>
      qspecl_then [`bits`, `d.range - lps`, `range - cut`, `gap - cut`, `u`, `d.offset`,
        `d.position`] mp_tac (SIMP_RULE bool_ss [LET_THM] finish_step) >>
      asm_rewrite_tac [] >> strip_tac >>
      asm_simp_tac bool_ss [pairTheory.UNCURRY_DEF, after_mps_def] >>
      `c.valMPS < 2` by first_assum ACCEPT_TAC >> asm_rewrite_tac [])
  >- (`d.range - lps <= d.offset` by decide_tac >>
      `w2n gap < lps * 2 ** 55` by metis_tac [window_compare] >>
      `window bits lps (w2n gap) u (d.offset - (d.range - lps)) d.position` by
        metis_tac [window_lps] >>
      `lps < 512` by decide_tac >>
      qspecl_then [`bits`, `lps`, `cut`, `gap`, `u`, `d.offset - (d.range - lps)`,
        `d.position`] mp_tac (SIMP_RULE bool_ss [LET_THM] finish_step) >>
      asm_rewrite_tac [] >> strip_tac >>
      asm_simp_tac bool_ss [pairTheory.UNCURRY_DEF, after_lps_def] >>
      `c.valMPS = 0 <=> 1 - c.valMPS = 1` by decide_tac >> asm_rewrite_tac [] >> decide_tac)
QED
val _ = export_theory();
