open HolKernel Parse boolLib bossLib arithmeticTheory listTheory wordsTheory wordsLib blastLib;
open combinTheory pairTheory alignmentTheory integerTheory integer_wordTheory arm8Theory arm8_stepTheory;
open YugoExecTheory YugoExportTheory YugoArm8Theory YugoArm8StepsTheory MachineTheory CabacStepTheory CabacValuesTheory MachineRunLib;
val _ = new_theory "CabacKernel";

val rotations = map (fn n => BBLAST_PROVE (mk_eq (
    let val w = if n = 23 then "93c45c8f" else "93c47c90"
        val th = DB.fetch "YugoArm8Steps" ("ym_step_" ^ w)
    in find_term (can (match_term ``v2w x : word64``)) (concl th) end,
    ``word_ror (s.REG 4w : word64) ^(numSyntax.term_of_int n)``))) [23, 31];
val code = kernel {code_def = y_step_2edecode_5fbin_arm8_code_def,
  returns_def = y_step_2edecode_5fbin_arm8_returns_def, size = 108, jumps = [], rewrites = rotations,
  replaced = []};

Theorem kernel_run:
  !s r gap used model r1 gap1 n picked.
    ym_environment s /\ EVERY (ym_word s.MEM s.PC) y_step_2edecode_5fbin_arm8_code /\
    aligned 3 (s.REG 0w) /\ aligned 3 (s.REG 1w) /\ aligned 3 (s.REG 2w) /\
    (!x. ym_region s.PC 108 x ==>
       ~(s.REG 5w + s.REG 3w = x) /\ ~ym_region (s.REG 0w) 8 x /\ ~ym_region (s.REG 1w) 8 x /\
       ~ym_region (s.REG 2w) 8 x) /\
    mem_dword s.MEM (s.REG 0w) = r /\ mem_dword s.MEM (s.REG 1w) = gap /\
    mem_dword s.MEM (s.REG 2w) = used /\ s.REG 4w = model /\
    0x8000000000000000w <=+ r /\ decode_word r gap model = (r1, gap1, n, picked) ==>
    ?k t. ym_steps y_step_2edecode_5fbin_arm8_code y_step_2edecode_5fbin_arm8_returns s.PC k s t /\
      t.PC = s.REG 30w /\ ym_preserved s t /\ t.REG 0w = picked /\
      t.MEM = put_dword (put_dword (put_dword
        ((s.REG 5w + s.REG 3w =+ w2w picked) s.MEM) (s.REG 0w) r1) (s.REG 1w) gap1)
        (s.REG 2w) (used + n2w n)
Proof
  rpt strip_tac >> start >>
  run_to code (0, 68) >> keep code >> run_to code (72, 88) >> keep code >> run_to code (92, 96) >> keep code >>
  run_to code (100, 100) >> keep code >> run_to code (104, 104) >>
  RULE_ASSUM_TAC (REWRITE_RULE [markerTheory.Abbrev_def]) >>
  `picked = v64 /\ r1 = v76 /\ gap1 = v80 /\ used + n2w n = v84` by
    (match_mp_tac final_values >>
     qexistsl_tac [`r`, `gap`, `model`, `v24`, `v28`, `v32`, `v36`, `v40`, `v44`, `v48`, `v52`, `v56`,
       `v60`, `v72`] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  ntac 4 (pop_assum (fn th => rewrite_tac [th])) >>
  simp_tac run_ss [ym_preserved_def, APPLY_UPDATE_THM]
QED
val _ = export_theory();
