open HolKernel Parse boolLib bossLib arithmeticTheory listTheory wordsTheory wordsLib blastLib;
open combinTheory pairTheory alignmentTheory arm8Theory arm8_stepTheory;
open YugoArm8Theory YugoArm8StepsTheory MachineTheory UnalignedTheory CabacWindowTheory CabacScanFrameTheory MachineRunLib CabacRefillLib;
val _ = new_theory "CabacScanRefill";
fun code n = kernel {code_def = y_scan_2escan_arm8_code_def, returns_def = y_scan_2escan_arm8_returns_def,
  size = 720, jumps = map MachineRunLib.jump [(0x3c, 0x68), (0x1d0, 0x1fc)],
  replaced = [("f8746895", step_f8746895), ("f8776896", step_f8776896)],
  rewrites = [carry_immediate n, GSYM swap_def, shift_three]};
fun refill (at, n, changed) = let
    val num = numSyntax.term_of_int
    val code = code n; val (c, r) = (#code code, #returns code)
    val limit = wordsSyntax.mk_wordii (n, 64)
  in save_thm ("refill_at_" ^ Int.toString at, prove (``!s pc post.
    ready pc s /\ s.PC = pc + n2w ^(num at) /\
    (!t. ready pc t /\ t.PC = pc + n2w ^(num (at + 48)) /\ frame ^changed s t /\ t.MEM = s.MEM /\
         t.REG 9w = (if ^limit <+ s.REG 10w then refill_word (s.REG 9w)
            (swap (mem_dword s.MEM (s.REG 4w + (s.REG 11w + s.REG 10w) >>> 3))) (s.REG 11w + s.REG 10w)
            else s.REG 9w) /\
         t.REG 10w = (if ^limit <+ s.REG 10w then 0w else s.REG 10w) /\
         t.REG 11w = (if ^limit <+ s.REG 10w then s.REG 11w + s.REG 10w else s.REG 11w) ==>
         ?k u. ym_steps ^c ^r pc k t u /\ post u) ==>
    ?k u. ym_steps ^c ^r pc k s u /\ post u``,
  rpt strip_tac >> qpat_x_assum `ready _ _` (strip_assume_tac o REWRITE_RULE [ready_def]) >>
  start_at at >> mp_tac (Q.INST [`a` |-> `s.REG 10w`] (flags n)) >>
  Cases_on `^limit <+ s.REG 10w` >> asm_rewrite_tac [] >> strip_tac
  >| [run_to code (at, at + 44), run_to code (at, at + 4), run_to code (at, at + 4)] >>
  RULE_ASSUM_TAC (REWRITE_RULE [markerTheory.Abbrev_def]) >>
  first_x_assum match_mp_tac >>
  asm_simp_tac run_ss [ready_def, frame_def, APPLY_UPDATE_THM, MEM, DE_MORGAN_THM, refill_word_def, small_shift])) end;
val pair_refill = refill (0x38, 27, ``[9w; 10w; 11w; 20w; 21w] : word5 list``);
val tail_refill = refill (0x1cc, 41, ``[9w; 10w; 11w; 22w; 23w] : word5 list``);
val _ = export_theory();
