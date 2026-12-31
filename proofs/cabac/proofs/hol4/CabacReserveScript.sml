open HolKernel Parse boolLib bossLib arithmeticTheory listTheory wordsTheory wordsLib;
open combinTheory pairTheory alignmentTheory arm8_stepTheory;
open integerTheory intLib YugoExecTheory YugoExportTheory YugoArm8Theory MachineTheory CabacMemoryTheory;
open CabacSpecTheory CabacAlgTheory CabacStreamTheory CabacWindowTheory CabacRefillReferenceTheory CabacRefill27Theory CabacRefill41Theory CabacRefill48Theory CabacCorrectTheory;
val _ = new_theory "CabacReserve";
val _ = intLib.deprecate_int ();

(* Where the arguments are: three aligned words, the input, and 88 bytes of code. SCTLR_EL1.A is
   clear when the system allows unaligned loads, which macOS and Linux do. *)
Definition input_placed_def:
  input_placed s code (data:word8 list) <=>
    ym_environment s /\ ~s.SCTLR_EL1.A /\ EVERY (ym_word s.MEM s.PC) code /\
    w2n s.PC + 88 <= 2 ** 64 /\
    w2n (s.REG 0w) + 8 <= 2 ** 64 /\ w2n (s.REG 0w) MOD 8 = 0 /\
    w2n (s.REG 1w) + 8 <= 2 ** 64 /\ w2n (s.REG 1w) MOD 8 = 0 /\
    w2n (s.REG 2w) + 8 <= 2 ** 64 /\ w2n (s.REG 2w) MOD 8 = 0 /\
    ym_separate (s.REG 0w) 8 s.PC 88 /\ ym_separate (s.REG 1w) 8 s.PC 88 /\
    ym_separate (s.REG 2w) 8 s.PC 88 /\ ym_separate (s.REG 1w) 8 (s.REG 0w) 8 /\
    ym_separate (s.REG 2w) 8 (s.REG 0w) 8 /\ ym_separate (s.REG 2w) 8 (s.REG 1w) 8 /\
    ym_view s.MEM (s.REG 3w) data
End
Theorem three_stores:
  !m p q r x y z.
    (!a. ym_region q 8 a ==> ~ym_region p 8 a) /\ (!a. ym_region r 8 a ==> ~ym_region p 8 a) /\
    (!a. ym_region r 8 a ==> ~ym_region q 8 a) ==>
    let n = put_dword (put_dword (put_dword m p x) q y) r (z:word64) in
      mem_dword n p = x /\ mem_dword n q = y /\ mem_dword n r = z /\
      !a. ~ym_region p 8 a /\ ~ym_region q 8 a /\ ~ym_region r 8 a ==> n a = m a
Proof
  rpt strip_tac >>
  `put_dword (put_dword (put_dword m p x) q y) r z = stored m p q r p (m p) x y z` by
    rewrite_tac [stored_def, APPLY_UPDATE_ID] >>
  asm_simp_tac bool_ss [LET_THM, stored_words] >> rpt strip_tac >>
  irule stored_other >> asm_rewrite_tac [] >> strip_tac >>
  `ym_region p 8 (p + n2w 0)` by (irule region_byte >> simp []) >>
  full_simp_tac bool_ss [WORD_ADD_0]
QED
Theorem refilled_window:
  !limit gap used cursor data word r off p gap1 used1 cursor1.
    refilled limit gap used cursor word = (gap1, used1, cursor1) /\
    window (stream data) r (w2n gap) (w2n used) off p /\ p = w2n cursor + w2n used /\ p < 2 ** 64 /\
    (limit <+ used ==> p DIV 8 + 8 <= LENGTH data /\
       word = ygx_bytes_word (TAKE 8 (DROP (p DIV 8) data))) ==>
    window (stream data) r (w2n gap1) (w2n used1) off p /\ used1 <=+ limit /\
    p = w2n cursor1 + w2n used1
Proof
  rpt gen_tac >> rewrite_tac [refilled_def] >> strip_tac >>
  `w2n (cursor + used) = p` by
    (asm_rewrite_tac [word_add_def, w2n_n2w, dimword_64] >> irule LESS_MOD >>
     qpat_x_assum `p < _` mp_tac >> asm_rewrite_tac [] >> simp []) >>
  `cursor + used = n2w p` by metis_tac [n2w_w2n] >>
  Cases_on `limit <+ used`
  >- (`window (stream data) r (w2n (refill_word gap word (n2w p))) 0 off p` by
        (match_mp_tac refill_keeps_window >> qexists_tac `w2n used` >> res_tac >>
         rpt conj_tac >> first_assum ACCEPT_TAC) >>
      `gap1 = refill_word gap word (n2w p) /\ used1 = 0w /\ cursor1 = n2w p` by
        (qpat_x_assum `_ = (gap1,_)` mp_tac >> asm_rewrite_tac [PAIR_EQ] >> metis_tac []) >>
      `w2n (n2w p : word64) = p` by metis_tac [] >>
      qpat_x_assum `p = _` kall_tac >>
      asm_rewrite_tac [word_0_n2w, ADD_0, WORD_LS, ZERO_LESS_EQ])
  >- (`gap1 = gap /\ used1 = used /\ cursor1 = cursor` by
        (qpat_x_assum `_ = (gap1,_)` mp_tac >> asm_rewrite_tac [PAIR_EQ] >> metis_tac []) >>
      ntac 3 (pop_assum (fn th => rewrite_tac [th])) >>
      full_simp_tac bool_ss [WORD_NOT_LOWER])
QED
Theorem byte_address:
  !x:word64. x >>> 3 = n2w (w2n x DIV 8)
Proof
  gen_tac >> rewrite_tac [GSYM w2n_11, w2n_lsr] >>
  `w2n x DIV 8 < 18446744073709551616` by
    (irule LESS_EQ_LESS_TRANS >> qexists_tac `w2n x` >>
     simp [DIV_LESS_EQ] >> metis_tac [w2n_lt, dimword_64]) >>
  asm_simp_tac std_ss [w2n_n2w, dimword_64]
QED
Definition next_word_def:
  next_word (data:word8 list) (place:word64) : word64 =
    ygx_bytes_word (TAKE 8 (DROP (w2n place DIV 8) data))
End
Theorem refilled_parts:
  !limit gap used cursor word.
    refilled limit gap used cursor word =
      (if limit <+ used then refill_word gap word (cursor + used) else gap,
       if limit <+ used then 0w else used, if limit <+ used then cursor + used else cursor)
Proof
  rpt gen_tac >> rewrite_tac [refilled_def] >> COND_CASES_TAC >> rewrite_tac []
QED
Theorem contract_bounds:
  !u c l n. u <= 55n /\ c <= 1152921504606846975n /\ (u <= n \/ c + u + 56 < 8 * l) ==>
    c + u < 18446744073709551616 /\ (n < u ==> (c + u) DIV 8 + 8 <= l)
Proof
  rpt gen_tac >> strip_tac >> (conj_tac >- decide_tac) >> strip_tac >- decide_tac >>
  `(c + u) DIV 8 < l - 7` suffices_by decide_tac >>
  simp [DIV_LT_X] >> decide_tac
QED

fun call value name = Q.X_CHOOSE_THEN name (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th]) >> assume_tac th)
  (Q.ISPEC value (METIS_PROVE [] ``!v:'a. ?n. v = n``));

fun results (n, refill, code_def, returns_def, equiv_def, reference_eq) = let
    val limit = wordsSyntax.mk_wordii (n, 64)
    val limit_value = EVAL ``w2n ^limit``
    val code = lhs (concl code_def)
    val returns = lhs (concl returns_def)
    val runs = prove (``!s data gap used cursor.
      input_placed s ^code data /\ mem_dword s.MEM (s.REG 0w) = gap /\
      mem_dword s.MEM (s.REG 1w) = used /\ mem_dword s.MEM (s.REG 2w) = cursor /\
      (^limit <+ used ==> w2n (cursor + used) DIV 8 + 8 <= LENGTH data) ==>
      ?k t. ym_steps ^code ^returns s.PC k s t /\ t.PC = s.REG 30w /\ ym_preserved s t /\
        refilled ^limit gap used cursor (next_word data (cursor + used)) =
          (mem_dword t.MEM (s.REG 0w), mem_dword t.MEM (s.REG 1w), mem_dword t.MEM (s.REG 2w)) /\
        !a. ~ym_region (s.REG 0w) 8 a /\ ~ym_region (s.REG 1w) 8 a /\ ~ym_region (s.REG 2w) 8 a ==>
          t.MEM a = s.MEM a``,
      rewrite_tac [input_placed_def] >> rpt strip_tac >>
      `aligned 3 (s.REG 0w) /\ aligned 3 (s.REG 1w) /\ aligned 3 (s.REG 2w)` by
        (rpt conj_tac >> match_mp_tac aligned_dword >> first_assum ACCEPT_TAC) >>
      `(!a. ym_region (s.REG 1w) 8 a ==> ~ym_region (s.REG 0w) 8 a) /\
       (!a. ym_region (s.REG 2w) 8 a ==> ~ym_region (s.REG 0w) 8 a) /\
       (!a. ym_region (s.REG 2w) 8 a ==> ~ym_region (s.REG 1w) 8 a) /\
       (!a. ym_region (s.REG 0w) 8 a ==> ~ym_region s.PC 88 a) /\
       (!a. ym_region (s.REG 1w) 8 a ==> ~ym_region s.PC 88 a) /\
       (!a. ym_region (s.REG 2w) 8 a ==> ~ym_region s.PC 88 a)` by
        (rpt conj_tac >> match_mp_tac apart >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
      `^limit <+ used ==> swap (mem_dword s.MEM (s.REG 3w + (cursor + used) >>> 3)) =
          next_word data (cursor + used)` by
        (strip_tac >> rewrite_tac [byte_address, next_word_def] >> irule swapped_load >>
         res_tac >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
      qspecl_then [`s`, `gap`, `used`, `cursor`] mp_tac refill >>
      impl_tac
      >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
          gen_tac >> strip_tac >> rpt conj_tac >> strip_tac >> res_tac) >>
      strip_tac >> qexistsl_tac [`k`, `t`] >>
      qmatch_asmsub_abbrev_tac `put_dword (put_dword (put_dword _ _ x) _ y) _ z` >>
      qspecl_then [`s.MEM`, `s.REG 0w`, `s.REG 1w`, `s.REG 2w`, `x`, `y`, `z`] mp_tac three_stores >>
      (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
      qpat_x_assum `t.MEM = _` (fn th => rewrite_tac [LET_THM, GSYM th]) >> BETA_TAC >>
      strip_tac >> asm_rewrite_tac [refilled_parts, PAIR_EQ] >>
      RULE_ASSUM_TAC (REWRITE_RULE [markerTheory.Abbrev_def]) >> asm_rewrite_tac [] >>
      Cases_on `^limit <+ used` >> res_tac >> asm_rewrite_tac [])
    val contract = let
        val (vars, body) = strip_forall (rhs (concl equiv_def))
        val (given, wanted) = dest_imp body
      in list_mk_forall (vars, mk_imp (mk_conj (``~(s:arm8_state).SCTLR_EL1.A``, given), wanted)) end
    val equiv = prove (contract,
      rpt gen_tac >> disch_then (strip_assume_tac o REWRITE_RULE
        [view_dword, MULT_RIGHT_1, INT_LE, INT_LT, INT_ADD, INT_MUL]) >>
      (`input_placed s ^code a4` by
        (rewrite_tac [input_placed_def] >> rpt conj_tac >> first_assum ACCEPT_TAC)) >>
      (qspecl_then [`w2n a2`, `w2n a3`, `LENGTH a4`, `^(numSyntax.term_of_int n)`] mp_tac contract_bounds >>
       (impl_tac >- (asm_rewrite_tac [])) >> strip_tac) >>
      `w2n (a3 + a2) = w2n a3 + w2n a2` by
        (rewrite_tac [word_add_def, w2n_n2w, dimword_64] >> irule LESS_MOD >> first_assum ACCEPT_TAC) >>
      `^limit <+ a2 ==> w2n (a3 + a2) DIV 8 + 8 <= LENGTH a4` by
        (rewrite_tac [WORD_LO, limit_value] >> asm_rewrite_tac []) >>
      qspecl_then [`s`, `a4`, `a1`, `a2`, `a3`] mp_tac runs >>
      (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
      qexistsl_tac [`k`, `t`, `mem_dword t.MEM (s.REG 0w)`, `mem_dword t.MEM (s.REG 1w)`,
        `mem_dword t.MEM (s.REG 2w)`] >>
      asm_rewrite_tac [view_dword] >>
      qpat_x_assum `refilled _ _ _ _ _ = _` (fn th => rewrite_tac [GSYM th]) >>
      rewrite_tac [reference_eq] >>
      qexists_tac `refilled ^limit a1 a2 a3 (next_word a4 (a3 + a2))` >> rewrite_tac [PAIR] >>
      irule refill_reference >> strip_tac >> res_tac >> asm_rewrite_tac [next_word_def])
    val decodes = prove (``!s data d r.
      input_placed s ^code data /\ d.position < 2 ** 64 /\
      reads (stream data) d r (mem_dword s.MEM (s.REG 0w)) (w2n (mem_dword s.MEM (s.REG 1w))) /\
      d.position = w2n (mem_dword s.MEM (s.REG 2w)) + w2n (mem_dword s.MEM (s.REG 1w)) /\
      (^limit <+ mem_dword s.MEM (s.REG 1w) ==> d.position DIV 8 + 8 <= LENGTH data) ==>
      ?k t. ym_steps ^code ^returns s.PC k s t /\ t.PC = s.REG 30w /\ ym_preserved s t /\
        reads (stream data) d r (mem_dword t.MEM (s.REG 0w)) (w2n (mem_dword t.MEM (s.REG 1w))) /\
        w2n (mem_dword t.MEM (s.REG 1w)) <= ^(numSyntax.term_of_int n) /\
        d.position = w2n (mem_dword t.MEM (s.REG 2w)) + w2n (mem_dword t.MEM (s.REG 1w)) /\
        !a. ~ym_region (s.REG 0w) 8 a /\ ~ym_region (s.REG 1w) 8 a /\ ~ym_region (s.REG 2w) 8 a ==>
          t.MEM a = s.MEM a``,
      rewrite_tac [reads_def] >> rpt strip_tac >>
      call `mem_dword s.MEM (s.REG 0w)` `gap` >>
      call `mem_dword s.MEM (s.REG 1w)` `used` >>
      call `mem_dword s.MEM (s.REG 2w)` `cursor` >>
      `w2n (cursor + used) = d.position` by
        (qpat_x_assum `d.position = _` (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th]) >> assume_tac th) >>
         asm_rewrite_tac [word_add_def, w2n_n2w, dimword_64] >> irule LESS_MOD >>
         qpat_x_assum `_ < _ ** _` mp_tac >> simp []) >>
      qspecl_then [`s`, `data`, `gap`, `used`, `cursor`] mp_tac runs >>
      (impl_tac
       >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> strip_tac >> res_tac >>
           qpat_assum `w2n (_ + _) = _` (fn th => rewrite_tac [th]) >> first_assum ACCEPT_TAC)) >> strip_tac >>
      qspecl_then [`^limit`, `gap`, `used`, `cursor`, `data`, `next_word data (cursor + used)`, `d.range`,
        `d.offset`, `d.position`, `mem_dword t.MEM (s.REG 0w)`, `mem_dword t.MEM (s.REG 1w)`,
        `mem_dword t.MEM (s.REG 2w)`] mp_tac refilled_window >>
      (impl_tac
       >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> strip_tac >> res_tac >>
           qpat_assum `w2n (_ + _) = _` (fn th => rewrite_tac [next_word_def, th]) >>
           first_assum ACCEPT_TAC)) >>
      rewrite_tac [WORD_LS, limit_value] >> strip_tac >>
      qexistsl_tac [`k`, `t`] >> rpt conj_tac >> first_assum ACCEPT_TAC)
  in (runs, equiv, decodes) end;
val (reserve_27_runs, reserve_27_equiv, reserve_27_decodes) = results (27, refill_27,
  y_step_2ereserve_5f27_arm8_code_def, y_step_2ereserve_5f27_arm8_returns_def, y_step_2ereserve_5f27_arm8_equiv_def, y_step_2ereserve_5f27_5fref_exec_runs_eq);
Theorem reserve_27_equiv = reserve_27_equiv;
Theorem reserve_27_decodes = reserve_27_decodes;
val (reserve_41_runs, reserve_41_equiv, reserve_41_decodes) = results (41, refill_41,
  y_step_2ereserve_5f41_arm8_code_def, y_step_2ereserve_5f41_arm8_returns_def, y_step_2ereserve_5f41_arm8_equiv_def, y_step_2ereserve_5f41_5fref_exec_runs_eq);
Theorem reserve_41_equiv = reserve_41_equiv;
Theorem reserve_41_decodes = reserve_41_decodes;
val (reserve_48_runs, reserve_48_equiv, reserve_48_decodes) = results (48, refill_48,
  y_step_2ereserve_5f48_arm8_code_def, y_step_2ereserve_5f48_arm8_returns_def, y_step_2ereserve_5f48_arm8_equiv_def, y_step_2ereserve_5f48_5fref_exec_runs_eq);
Theorem reserve_48_equiv = reserve_48_equiv;
Theorem reserve_48_decodes = reserve_48_decodes;
val _ = export_theory();
