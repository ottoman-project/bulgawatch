open HolKernel Parse boolLib bossLib arithmeticTheory listTheory wordsTheory wordsLib blastLib;
open combinTheory pairTheory alignmentTheory arm8Theory arm8_stepTheory;
open YugoArm8Theory YugoArm8StepsTheory MachineTheory CabacScanFrameTheory MachineRunLib;
val _ = new_theory "CabacScanEdge";
val sums = map (fn (a, b) => WORD_DECIDE (mk_eq (``(x:word64) + ^a + ^b``, ``(x:word64) + ^(rhs (concl (EVAL ``^a + ^b : word64``)))``)))
  [(``0xFFFFFFFFFFFFFFD0w:word64``, ``8w:word64``), (``0xFFFFFFFFFFFFFFD0w:word64``, ``16w:word64``),
   (``0xFFFFFFFFFFFFFFD8w:word64``, ``16w:word64``), (``0xFFFFFFFFFFFFFFD0w:word64``, ``32w:word64``),
   (``0xFFFFFFFFFFFFFFE0w:word64``, ``8w:word64``), (``0xFFFFFFFFFFFFFFF0w:word64``, ``8w:word64``),
   (``0xFFFFFFFFFFFFFFD0w:word64``, ``24w:word64``), (``0xFFFFFFFFFFFFFFD0w:word64``, ``40w:word64``),
   (``16w:word64``, ``8w:word64``), (``32w:word64``, ``8w:word64``)];
val code = kernel {code_def = y_scan_2escan_arm8_code_def, returns_def = y_scan_2escan_arm8_returns_def,
  size = 720, replaced = [], rewrites = [], jumps = sums};
val (c, r) = (#code code, #returns code);
Definition pushed_def:
  pushed (s:arm8_state) =
    put_dword (put_dword (put_dword (put_dword (put_dword (put_dword s.MEM
      (s.SP_EL0 + 0xFFFFFFFFFFFFFFD0w) (s.REG 24w)) (s.SP_EL0 + 0xFFFFFFFFFFFFFFD8w) (s.REG 23w))
      (s.SP_EL0 + 0xFFFFFFFFFFFFFFE0w) (s.REG 22w)) (s.SP_EL0 + 0xFFFFFFFFFFFFFFE8w) (s.REG 21w))
      (s.SP_EL0 + 0xFFFFFFFFFFFFFFF0w) (s.REG 20w)) (s.SP_EL0 + 0xFFFFFFFFFFFFFFF8w) (s.REG 19w)
End
fun later q = qpat_x_assum q (fn th => assume_tac (EQ_MP (SYM (SPEC (concl th) markerTheory.Abbrev_def)) th));
Theorem prologue:
  !s post.
    ym_environment s /\ ~s.SCTLR_EL1.A /\ EVERY (ym_word s.MEM s.PC) ^c /\
    aligned 3 (s.REG 0w) /\ aligned 3 (s.REG 0w + 16w) /\ aligned 3 (s.SP_EL0 + 0xFFFFFFFFFFFFFFD0w) /\
    aligned 3 (s.SP_EL0 + 0xFFFFFFFFFFFFFFE0w) /\ aligned 3 (s.SP_EL0 + 0xFFFFFFFFFFFFFFF0w) /\
    (!x. ym_region s.PC 720 x ==>
       ~ym_region (s.SP_EL0 + 0xFFFFFFFFFFFFFFD0w) 8 x /\ ~ym_region (s.SP_EL0 + 0xFFFFFFFFFFFFFFD8w) 8 x /\
       ~ym_region (s.SP_EL0 + 0xFFFFFFFFFFFFFFE0w) 8 x /\ ~ym_region (s.SP_EL0 + 0xFFFFFFFFFFFFFFE8w) 8 x /\
       ~ym_region (s.SP_EL0 + 0xFFFFFFFFFFFFFFF0w) 8 x /\ ~ym_region (s.SP_EL0 + 0xFFFFFFFFFFFFFFF8w) 8 x) /\
    (!t. ready s.PC t /\ t.PC = s.PC + 0x2cw /\ t.MEM = pushed s /\ t.SP_EL0 = s.SP_EL0 + 0xFFFFFFFFFFFFFFD0w /\
         (!q. ~MEM q [8w; 9w; 10w; 11w; 12w; 13w; 14w; 15w; 16w] ==> t.REG q = s.REG q) /\
         t.REG 8w = mem_dword (pushed s) (s.REG 0w) /\ t.REG 9w = mem_dword (pushed s) (s.REG 0w + 8w) /\
         t.REG 11w = mem_dword (pushed s) (s.REG 0w + 24w) /\ t.REG 10w = 0w /\ t.REG 12w = 0w /\ t.REG 15w = 0w /\
         t.REG 13w = s.REG 3w - mem_dword (pushed s) (s.REG 0w + 16w) /\
         t.REG 14w = s.REG 2w + mem_dword (pushed s) (s.REG 0w + 16w) /\ t.REG 16w = 0x8000000000000000w ==>
         ?k u. ym_steps ^c ^r s.PC k t u /\ post u) ==>
    ?k u. ym_steps ^c ^r s.PC k s u /\ post u
Proof
  rpt strip_tac >> later `!t. ready _ _ /\ _ ==> _` >> start >>
  run_to code (0, 0) >>
  keep code >>
  run_to code (4, 4) >>
  keep code >>
  run_to code (8, 8) >>
  keep code >>
  run_to code (0xc, 0x28) >>
  RULE_ASSUM_TAC (REWRITE_RULE [markerTheory.Abbrev_def]) >>
  first_x_assum match_mp_tac >>
  rewrite_tac [ready_def, pushed_def] >>
  simp_tac run_ss [APPLY_UPDATE_THM, MEM, DE_MORGAN_THM] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> asm_rewrite_tac []
QED
Theorem epilogue:
  !s pc post m. ready pc s /\ s.PC = pc + 0x2b4w /\
    aligned 3 (s.REG 0w) /\ aligned 3 (s.REG 0w + 16w) /\ aligned 3 (s.REG 0w + 32w) /\
    aligned 3 s.SP_EL0 /\ aligned 3 (s.SP_EL0 + 16w) /\ aligned 3 (s.SP_EL0 + 32w) /\
    (!x. ym_region pc 720 x ==>
       ~ym_region (s.REG 0w) 8 x /\ ~ym_region (s.REG 0w + 8w) 8 x /\ ~ym_region (s.REG 0w + 16w) 8 x /\
       ~ym_region (s.REG 0w + 24w) 8 x /\ ~ym_region (s.REG 0w + 32w) 8 x) /\
    m = put_dword (put_dword (put_dword (put_dword (put_dword s.MEM (s.REG 0w) (s.REG 8w)) (s.REG 0w + 8w) (s.REG 9w))
      (s.REG 0w + 16w) (s.REG 10w)) (s.REG 0w + 24w) (s.REG 11w)) (s.REG 0w + 32w) (s.REG 12w) /\
    (!u. u.PC = s.REG 30w /\ u.PSTATE.EL = s.PSTATE.EL /\ u.MEM = m /\ u.SP_EL0 = s.SP_EL0 + 48w /\
         u.REG 24w = mem_dword m s.SP_EL0 /\ u.REG 23w = mem_dword m (s.SP_EL0 + 8w) /\
         u.REG 22w = mem_dword m (s.SP_EL0 + 16w) /\ u.REG 21w = mem_dword m (s.SP_EL0 + 24w) /\
         u.REG 20w = mem_dword m (s.SP_EL0 + 32w) /\ u.REG 19w = mem_dword m (s.SP_EL0 + 40w) /\
         (!q. ~MEM q [19w; 20w; 21w; 22w; 23w; 24w] ==> u.REG q = s.REG q) ==> post u) ==>
    ?k u. ym_steps ^c ^r pc k s u /\ post u
Proof
  rpt strip_tac >> qpat_x_assum `ready _ _` (strip_assume_tac o REWRITE_RULE [ready_def]) >>
  later `!u. _ /\ _ ==> post u` >> start_at 0x2b4 >> run_to code (0x2b4, 0x2b4) >> keep code >> run_to code (0x2b8, 0x2b8) >> keep code >>
  run_to code (0x2bc, 0x2bc) >> keep code >> run_to code (0x2c0, 0x2cc) >>
  RULE_ASSUM_TAC (REWRITE_RULE [markerTheory.Abbrev_def]) >>
  first_x_assum match_mp_tac >>
  asm_simp_tac run_ss [APPLY_UPDATE_THM, MEM, DE_MORGAN_THM]
QED
val _ = export_theory();
