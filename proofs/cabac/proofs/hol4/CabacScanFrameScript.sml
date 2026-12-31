open HolKernel Parse boolLib bossLib listTheory wordsTheory arm8Theory YugoArm8Theory;
val _ = new_theory "CabacScanFrame";
Definition ready_def:
  ready pc (s:arm8_state) <=>
    s.exception = NoException /\ s.PSTATE.EL = 0w /\ aligned 2 pc /\
    ~s.SCTLR_EL1.E0E /\ ~s.SCTLR_EL1.SA0 /\ ~s.SCTLR_EL1.A /\ ~s.TCR_EL1.TBI0 /\ ~s.TCR_EL1.TBI1 /\
    EVERY (ym_word s.MEM pc) y_scan_2escan_arm8_code
End
Definition frame_def:
  frame regs (s:arm8_state) (t:arm8_state) <=>
    t.SP_EL0 = s.SP_EL0 /\ !q. ~MEM q regs ==> t.REG q = s.REG q
End
Theorem frame_trans:
  !a b s t u. frame a s t /\ frame b t u ==> frame (a ++ b) s u
Proof
  rewrite_tac [frame_def, MEM_APPEND] >> rpt strip_tac >> fs []
QED
val _ = export_theory();
