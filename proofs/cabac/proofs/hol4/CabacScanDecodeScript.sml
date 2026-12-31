open HolKernel Parse boolLib bossLib arithmeticTheory listTheory wordsTheory wordsLib blastLib;
open combinTheory pairTheory alignmentTheory arm8Theory arm8_stepTheory;
open YugoArm8Theory YugoArm8StepsTheory MachineTheory CabacStepTheory CabacValuesTheory CabacScanFrameTheory MachineRunLib;
val _ = new_theory "CabacScanDecode";
fun rotation (word, n) = let
    val bits = find_term (can (match_term ``v2w x : word64``)) (concl (DB.fetch "YugoArm8Steps" ("ym_step_" ^ word)))
    val x = ``x : word64``
    val bits = Term.subst [find_term (can (match_term ``(s:arm8_state).REG r``)) bits |-> x] bits
    val th = GEN x (BBLAST_PROVE (mk_eq (bits, ``word_ror ^x ^(numSyntax.term_of_int n)``)))
  in Thm.delete_proof th; th end;
val code = kernel {code_def = y_scan_2escan_arm8_code_def, returns_def = y_scan_2escan_arm8_returns_def,
  size = 720, jumps = [], replaced = [], rewrites = map rotation [("93c15c37", 23), ("93c17c36", 31)]};
val (c, r) = (#code code, #returns code);
fun reg n = wordsSyntax.mk_wordii (n, 5);
fun decode (at, model, base) = let
    val num = numSyntax.term_of_int
    fun v k = [QUOTE ("v" ^ Int.toString (at + k - 24))]
    val goal = ``!s pc post r1 gap1 n picked.
      ready pc s /\ s.PC = pc + n2w ^(num at) /\ 0x8000000000000000w <=+ s.REG 8w /\
      (!x. ym_region pc 720 x ==> ~(s.REG ^(reg base) + s.REG 15w = x)) /\
      decode_word (s.REG 8w) (s.REG 9w) (s.REG ^(reg model)) = (r1, gap1, n, picked) /\
      (!t. ready pc t /\ t.PC = pc + n2w ^(num (at + 64)) /\
           frame [1w; 8w; 9w; 10w; 20w; 21w; 22w; 23w] s t /\
           t.REG 8w = r1 /\ t.REG 9w = gap1 /\ t.REG 10w = s.REG 10w + n2w n /\ t.REG 1w = picked /\
           t.MEM = (s.REG ^(reg base) + s.REG 15w =+ w2w picked) s.MEM ==>
           ?k u. ym_steps ^c ^r pc k t u /\ post u) ==>
      ?k u. ym_steps ^c ^r pc k s u /\ post u``
  in save_thm ("decode_at_" ^ Int.toString at, prove (goal,
    rpt strip_tac >> qpat_x_assum `ready _ _` (strip_assume_tac o REWRITE_RULE [ready_def]) >>
    start_at at >> run_to code (at, at + 44) >> keep code >> run_to code (at + 48, at + 60) >>
    RULE_ASSUM_TAC (REWRITE_RULE [markerTheory.Abbrev_def]) >>
    `picked = ^(mk_var ("v" ^ Int.toString (at + 40), ``:word64``)) /\
     r1 = ^(mk_var ("v" ^ Int.toString (at + 52), ``:word64``)) /\
     gap1 = ^(mk_var ("v" ^ Int.toString (at + 56), ``:word64``)) /\
     s.REG 10w + n2w n = ^(mk_var ("v" ^ Int.toString (at + 60), ``:word64``))` by
      (match_mp_tac final_values >>
       qexistsl_tac ([`s.REG 8w`, `s.REG 9w`, [QUOTE ("s.REG " ^ Int.toString model ^ "w")]] @
         map v [24, 28, 32, 36, 40, 44, 48, 52, 56, 60, 72]) >>
       rpt conj_tac >> first_assum ACCEPT_TAC) >>
    first_x_assum match_mp_tac >>
    ntac 4 (pop_assum (fn th => rewrite_tac [th])) >>
    simp_tac run_ss [ready_def, frame_def, APPLY_UPDATE_THM, MEM, DE_MORGAN_THM] >>
    rpt conj_tac >> first_assum ACCEPT_TAC)) end;
val decoded = map decode [(0x9c, 1, 2), (0xe4, 5, 14), (0x130, 7, 2), (0x178, 19, 14), (0x214, 1, 2), (0x25c, 5, 14)];
val _ = export_theory();
