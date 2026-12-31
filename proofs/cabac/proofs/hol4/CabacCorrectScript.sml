open HolKernel Parse boolLib bossLib arithmeticTheory listTheory wordsTheory wordsLib;
open combinTheory pairTheory alignmentTheory integerTheory integer_wordTheory intLib arm8_stepTheory;
open YugoExportTheory YugoArm8Theory MachineTheory CabacMemoryTheory CabacStepTheory CabacReferenceTheory CabacValuesTheory CabacKernelTheory CabacSpecTheory CabacAlgTheory CabacRowsTheory CabacTableTheory;
val _ = new_theory "CabacCorrect";
Theorem range_int:
  !a:word64. (&(w2n a) >= (9223372036854775808:int)) <=> 0x8000000000000000w <=+ a
Proof
  simp [WORD_LS, int_ge]
QED
Theorem index_num:
  !(w:word64) n. 0 <= w2i w /\ w2i w < &n ==> ?i. w = n2w i /\ i < n
Proof
  rpt strip_tac >> qexists_tac `w2n w` >> rewrite_tac [n2w_w2n] >>
  Cases_on `word_msb w`
  >- (`w2i w < 0` by metis_tac [w2i_lt_0, word_msb_neg] >>
      metis_tac [INT_LET_TRANS, INT_LT_REFL])
  >- (fs [w2i_def])
QED
Theorem apart:
  !a n b m. ym_separate a n b m /\ w2n a + n <= 2 ** 64 /\ w2n b + m <= 2 ** 64 ==>
    !x. ym_region a n x ==> ~ym_region b m x
Proof
  metis_tac [separate_apart]
QED
val [stored_word_0, stored_word_1, stored_word_2] =
  map (GEN_ALL o DISCH_ALL) (CONJUNCTS (UNDISCH (SPEC_ALL stored_words)));
Definition placed_def:
  placed s (states:word8 list) index <=>
    ym_environment s /\ EVERY (ym_word s.MEM s.PC) y_step_2edecode_5fbin_arm8_code /\
    w2n s.PC + 108 <= 2 ** 64 /\
    w2n (s.REG 0w) + 8 <= 2 ** 64 /\ w2n (s.REG 0w) MOD 8 = 0 /\
    w2n (s.REG 1w) + 8 <= 2 ** 64 /\ w2n (s.REG 1w) MOD 8 = 0 /\
    w2n (s.REG 2w) + 8 <= 2 ** 64 /\ w2n (s.REG 2w) MOD 8 = 0 /\
    ym_separate (s.REG 0w) 8 s.PC 108 /\ ym_separate (s.REG 1w) 8 s.PC 108 /\
    ym_separate (s.REG 2w) 8 s.PC 108 /\ ym_separate (s.REG 1w) 8 (s.REG 0w) 8 /\
    ym_separate (s.REG 2w) 8 (s.REG 0w) 8 /\ ym_separate (s.REG 2w) 8 (s.REG 1w) 8 /\
    LENGTH states < 2 ** 63 /\ index < LENGTH states /\ s.REG 3w = n2w index /\
    w2n (s.REG 5w) + LENGTH states <= 2 ** 64 /\ ym_view s.MEM (s.REG 5w) states /\
    ym_separate (s.REG 5w) (LENGTH states) s.PC 108 /\
    ym_separate (s.REG 5w) (LENGTH states) (s.REG 0w) 8 /\
    ym_separate (s.REG 5w) (LENGTH states) (s.REG 1w) 8 /\
    ym_separate (s.REG 5w) (LENGTH states) (s.REG 2w) 8
End
Theorem decode_bin_runs:
  !s states index r1 gap1 n picked.
    placed s states index /\ 0x8000000000000000w <=+ mem_dword s.MEM (s.REG 0w) /\
    decode_word (mem_dword s.MEM (s.REG 0w)) (mem_dword s.MEM (s.REG 1w)) (s.REG 4w) =
      (r1,gap1,n,picked) ==>
    ?k t. ym_steps y_step_2edecode_5fbin_arm8_code y_step_2edecode_5fbin_arm8_returns s.PC k s t /\
      t.PC = s.REG 30w /\ ym_preserved s t /\ t.REG 0w = picked /\
      mem_dword t.MEM (s.REG 0w) = r1 /\ mem_dword t.MEM (s.REG 1w) = gap1 /\
      mem_dword t.MEM (s.REG 2w) = mem_dword s.MEM (s.REG 2w) + n2w n /\
      ym_view t.MEM (s.REG 5w) (LUPDATE (w2w picked) index states) /\
      !a. a <> s.REG 5w + n2w index /\ ~ym_region (s.REG 0w) 8 a /\ ~ym_region (s.REG 1w) 8 a /\
          ~ym_region (s.REG 2w) 8 a ==> t.MEM a = s.MEM a
Proof
  rewrite_tac [placed_def] >> rpt strip_tac >>
  `aligned 3 (s.REG 0w) /\ aligned 3 (s.REG 1w) /\ aligned 3 (s.REG 2w)` by
    metis_tac [aligned_dword] >>
  `ym_region (s.REG 5w) (LENGTH states) (s.REG 5w + n2w index)` by
    (irule byte_in_span >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `(!a. ym_region (s.REG 5w) (LENGTH states) a ==> ~ym_region (s.REG 0w) 8 a) /\
   (!a. ym_region (s.REG 5w) (LENGTH states) a ==> ~ym_region (s.REG 1w) 8 a) /\
   (!a. ym_region (s.REG 5w) (LENGTH states) a ==> ~ym_region (s.REG 2w) 8 a) /\
   (!a. ym_region (s.REG 1w) 8 a ==> ~ym_region (s.REG 0w) 8 a) /\
   (!a. ym_region (s.REG 2w) 8 a ==> ~ym_region (s.REG 0w) 8 a) /\
   (!a. ym_region (s.REG 2w) 8 a ==> ~ym_region (s.REG 1w) 8 a) /\
   (!a. ym_region (s.REG 0w) 8 a ==> ~ym_region s.PC 108 a) /\
   (!a. ym_region (s.REG 1w) 8 a ==> ~ym_region s.PC 108 a) /\
   (!a. ym_region (s.REG 2w) 8 a ==> ~ym_region s.PC 108 a) /\
   (!a. ym_region (s.REG 5w) (LENGTH states) a ==> ~ym_region s.PC 108 a)` by
    (rpt conj_tac >> match_mp_tac apart >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qspecl_then [`s`, `mem_dword s.MEM (s.REG 0w)`, `mem_dword s.MEM (s.REG 1w)`,
    `mem_dword s.MEM (s.REG 2w)`, `s.REG 4w`, `r1`, `gap1`, `n`, `picked`] mp_tac kernel_run >>
  qpat_assum `s.REG 3w = _` (fn th => rewrite_tac [th]) >>
  impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      gen_tac >> strip_tac >> rpt conj_tac >> strip_tac >>
      TRY (qpat_x_assum `_ + _ = x` (SUBST_ALL_TAC o SYM)) >> res_tac) >>
  strip_tac >> qexistsl_tac [`k`, `t`] >>
  pop_assum (assume_tac o REWRITE_RULE [GSYM stored_def]) >> asm_rewrite_tac [] >>
  rpt conj_tac
  >- (irule stored_word_0 >> rpt conj_tac >> first_assum ACCEPT_TAC)
  >- (irule stored_word_1 >> rpt conj_tac >> first_assum ACCEPT_TAC)
  >- (irule stored_word_2 >> rpt conj_tac >> first_assum ACCEPT_TAC)
  >- (irule stored_bytes >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      gen_tac >> strip_tac >> res_tac >> rpt conj_tac >> first_assum ACCEPT_TAC)
  >- (rpt strip_tac >> irule stored_other >> rpt conj_tac >> first_assum ACCEPT_TAC)
QED

Theorem decode_bin_equiv:
  y_step_2edecode_5fbin_arm8_equiv
Proof
  rewrite_tac [y_step_2edecode_5fbin_arm8_equiv_def, range_int] >> rpt strip_tac >>
  qpat_x_assum `a5 = _` SUBST_ALL_TAC >>
  qpat_x_assum `w2i a4 >= 0` (assume_tac o REWRITE_RULE [int_ge]) >>
  drule_all index_num >> disch_then (qx_choose_then `index` strip_assume_tac) >>
  qpat_x_assum `a4 = n2w _` SUBST_ALL_TAC >>
  qpat_x_assum `n2w index = s.REG 3w` (assume_tac o SYM) >>
  RULE_ASSUM_TAC (REWRITE_RULE [view_dword, MULT_RIGHT_1]) >>
  `placed s a6 index` by
    (rewrite_tac [placed_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `?range1 gap1 n picked. decode_word a1 a2 (s.REG 4w) = (range1, gap1, n, picked)` by
    metis_tac [PAIR] >>
  `range1 <> 0w` by (drule_all range_kept >> rewrite_tac []) >>
  `ym_region (s.REG 5w) (LENGTH a6) (s.REG 5w + n2w index)` by
    (irule byte_in_span >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qspecl_then [`s`, `a6`, `index`, `range1`, `gap1`, `n`, `picked`] mp_tac decode_bin_runs >>
  asm_rewrite_tac [] >> strip_tac >>
  qexistsl_tac [`k`, `t`, `picked`, `range1`, `gap1`, `a3 + n2w n`, `LUPDATE (w2w picked) index a6`] >>
  asm_rewrite_tac [LENGTH_LUPDATE, view_dword, MULT_RIGHT_1] >> conj_tac
  >- (rpt strip_tac >> first_x_assum irule >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      strip_tac >> qpat_x_assum `addr = _` SUBST_ALL_TAC >> res_tac)
  >- (irule reference_runs >> asm_rewrite_tac [])
QED

Definition reads_def:
  reads bits (d:decoder) (range:word64) (gap:word64) u <=>
    w2n range = d.range * 2 ** 55 /\ 256 <= d.range /\ d.range < 512 /\
    window bits d.range (w2n gap) u d.offset d.position
End

Theorem decode_bin_decodes:
  !s states index bits d c u.
    placed s states index /\ c.pStateIdx < 64 /\ c.valMPS < 2 /\ EL index states = context_byte c /\
    s.REG 4w = EL (w2n (EL index states)) cabac_rows /\
    reads bits d (mem_dword s.MEM (s.REG 0w)) (mem_dword s.MEM (s.REG 1w)) u /\ u + 7 <= 55 ==>
    let (bin, d1, c1) = decode_decision bits d c in
    ?k t n.
      ym_steps y_step_2edecode_5fbin_arm8_code y_step_2edecode_5fbin_arm8_returns s.PC k s t /\
      t.PC = s.REG 30w /\ ym_preserved s t /\ n <= 7 /\ bin < 2 /\
      (word_bit 16 (t.REG 0w) <=> bin = 1) /\
      reads bits d1 (mem_dword t.MEM (s.REG 0w)) (mem_dword t.MEM (s.REG 1w)) (u + n) /\
      mem_dword t.MEM (s.REG 2w) = mem_dword s.MEM (s.REG 2w) + n2w n /\
      ym_view t.MEM (s.REG 5w) (LUPDATE (context_byte c1) index states) /\
      !a. ~ym_region (s.REG 0w) 8 a /\ ~ym_region (s.REG 1w) 8 a /\ ~ym_region (s.REG 2w) 8 a /\
          a <> s.REG 5w + n2w index ==> t.MEM a = s.MEM a
Proof
  rpt strip_tac >>
  `row_for (s.REG 4w) c` by metis_tac [shipped_rows] >>
  `?r1 gap1 n picked. decode_word (mem_dword s.MEM (s.REG 0w)) (mem_dword s.MEM (s.REG 1w))
     (s.REG 4w) = (r1,gap1,n,picked)` by metis_tac [PAIR] >>
  `?bin d1 c1. decode_decision bits d c = (bin,d1,c1)` by metis_tac [PAIR] >>
  qpat_x_assum `reads _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [reads_def]) >>
  `0x8000000000000000w <=+ mem_dword s.MEM (s.REG 0w)` by
    (asm_rewrite_tac [WORD_LS] >> irule LESS_EQ_TRANS >> qexists_tac `256 * 2 ** 55` >>
     conj_tac >- EVAL_TAC >> asm_rewrite_tac [LE_MULT_RCANCEL]) >>
  qspecl_then [`bits`, `d`, `c`, `mem_dword s.MEM (s.REG 0w)`, `mem_dword s.MEM (s.REG 1w)`,
    `s.REG 4w`, `u`] mp_tac decode_word_correct >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_assum `decode_word _ _ _ = _` (fn th => rewrite_tac [th]) >>
  qpat_assum `decode_decision _ _ _ = _` (fn th => rewrite_tac [th]) >>
  simp_tac bool_ss [LET_THM, pairTheory.UNCURRY_DEF] >> strip_tac >>
  qpat_x_assum `d1.position = _` kall_tac >>
  qspecl_then [`s`, `states`, `index`, `r1`, `gap1`, `n`, `picked`] mp_tac decode_bin_runs >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  qexistsl_tac [`k`, `t`, `n`] >>
  qpat_x_assum `w2w picked = _` (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th])) >>
  asm_rewrite_tac [reads_def] >> rpt strip_tac >> first_x_assum irule >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED
val _ = export_theory();
