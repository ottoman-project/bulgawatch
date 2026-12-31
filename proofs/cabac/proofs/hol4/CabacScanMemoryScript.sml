open HolKernel Parse boolLib bossLib arithmeticTheory listTheory rich_listTheory wordsTheory wordsLib;
open combinTheory pairTheory alignmentTheory arm8Theory arm8_stepTheory YugoArm8Theory MachineTheory CabacMemoryTheory;
open CabacStepTheory CabacScanSpecTheory CabacScanInvariantTheory;
val _ = new_theory "CabacScanMemory";

Theorem add_small:
  !(a:word64) k. w2n a + k < 2 ** 64 ==> w2n (a + n2w k) = w2n a + k
Proof
  rpt strip_tac >> `k < 2 ** 64` by decide_tac >>
  rewrite_tac [word_add_def, w2n_n2w, dimword_64] >> full_simp_tac std_ss []
QED
Theorem region_inside:
  !(b:word64) k n m x. k + n <= m /\ m < 2 ** 64 /\ ym_region (b + n2w k) n x ==> ym_region b m x
Proof
  rewrite_tac [ym_region_def] >> rpt strip_tac >>
  `w2n (x - (b + n2w k)) + k < 2 ** 64` by decide_tac >>
  `x - b = (x - (b + n2w k)) + n2w k` by rewrite_tac [WORD_SUB_PLUS, WORD_SUB_ADD] >>
  pop_assum SUBST1_TAC >> drule add_small >> disch_then SUBST1_TAC >> decide_tac
QED
Theorem region_after:
  !(b:word64) n x. 8 + n < 2 ** 64 /\ ym_region b 8 x ==> ~ym_region (b + 8w) n x
Proof
  rewrite_tac [ym_region_def] >> rpt strip_tac >>
  `w2n (x - (b + 8w)) + 8 < 2 ** 64` by decide_tac >>
  `x - b = (x - (b + 8w)) + 8w` by rewrite_tac [WORD_SUB_PLUS, WORD_SUB_ADD] >>
  drule add_small >> pop_assum (fn th => rewrite_tac [GSYM th]) >> decide_tac
QED
Definition put_words_def:
  put_words m b [] = m /\
  put_words m b (v :: vs) = put_words (put_dword m b v) (b + 8w) vs
End
Theorem put_words_other:
  !vs m b x. 8 * LENGTH vs < 2 ** 64 /\ ~ym_region b (8 * LENGTH vs) x ==> put_words m b vs x = m x
Proof
  Induct >> rewrite_tac [put_words_def, LENGTH] >> rpt strip_tac >>
  `~ym_region b 8 x` by
    (strip_tac >> qpat_x_assum `~_` mp_tac >> rewrite_tac [] >> match_mp_tac region_inside >>
     qexistsl_tac [`0`, `8`] >> asm_rewrite_tac [WORD_ADD_0] >> decide_tac) >>
  `~ym_region (b + 8w) (8 * LENGTH vs) x` by
    (strip_tac >> qpat_x_assum `~ym_region b (8 * SUC _) x` mp_tac >> rewrite_tac [] >> match_mp_tac region_inside >>
     qexistsl_tac [`8`, `8 * LENGTH vs`] >> asm_rewrite_tac [] >> decide_tac) >>
  `8 * LENGTH vs < 2 ** 64` by decide_tac >>
  metis_tac [put_dword_other]
QED
Theorem put_words_get:
  !vs m b i. 8 * LENGTH vs < 2 ** 64 /\ i < LENGTH vs ==> mem_dword (put_words m b vs) (b + n2w (8 * i)) = EL i vs
Proof
  Induct >> rewrite_tac [put_words_def, LENGTH, prim_recTheory.NOT_LESS_0] >> rpt strip_tac >>
  `8 * LENGTH vs < 2 ** 64 /\ 8 + 8 * LENGTH vs < 2 ** 64` by decide_tac >>
  Cases_on `i`
  >- (rewrite_tac [MULT_CLAUSES, WORD_ADD_0, EL, HD] >>
      `mem_dword (put_words (put_dword m b h) (b + 8w) vs) b = mem_dword (put_dword m b h) b` by
        (irule mem_dword_other >> rpt strip_tac >> irule put_words_other >> metis_tac [region_after]) >>
      asm_rewrite_tac [put_dword_same]) >>
  `b + n2w (8 * SUC n) = b + 8w + n2w (8 * n)` by
    (rewrite_tac [GSYM WORD_ADD_ASSOC, word_add_n2w, MULT_SUC]) >>
  asm_rewrite_tac [EL, TL] >> first_x_assum irule >> decide_tac
QED
Theorem view_dwords:
  !m b (xs:word64 list) k. ym_view m b xs /\ k < LENGTH xs ==> mem_dword m (b + n2w k << 3) = EL k xs
Proof
  rpt strip_tac >> rewrite_tac [GSYM view_dword] >> qpat_x_assum `ym_view _ _ _` mp_tac >>
  rewrite_tac [ym_view_def] >> disch_then (drule_then assume_tac) >>
  gen_tac >> rewrite_tac [LENGTH, ONE, prim_recTheory.LESS_THM, prim_recTheory.NOT_LESS_0] >> strip_tac >> asm_rewrite_tac [EL, HD] >>
  simp_tac std_ss [dimindex_64, GSYM WORD_ADD_ASSOC, WORD_MUL_LSL, word_mul_n2w, word_add_n2w, MULT_COMM]
QED

Theorem group_view:
  !m b f (contexts:(context # context) list). ym_view m b (MAP (\c. context_byte (f c)) contexts) <=>
    !j. j < LENGTH contexts ==> m (b + n2w j) = context_byte (f (EL j contexts))
Proof
  rewrite_tac [view_bytes, LENGTH_MAP] >> rpt gen_tac >> eq_tac >> rpt strip_tac >> res_tac >>
  full_simp_tac std_ss [EL_MAP]
QED
val _ = export_theory();
