structure CabacRefillLib =
struct
open HolKernel Parse boolLib bossLib arithmeticTheory listTheory wordsTheory wordsLib blastLib;
open combinTheory pairTheory alignmentTheory arm8Theory arm8_stepTheory;
open YugoExecTheory YugoArm8Theory YugoArm8StepsTheory MachineTheory CabacValuesTheory UnalignedTheory CabacWindowTheory MachineRunLib;

fun carry_immediate n = let val w = wordsSyntax.mk_wordii (n, 64) in
  GEN ``a:word64`` (CONV_RULE (LAND_CONV (REWRITE_CONV [EVAL ``w2n (~^w)``])) (Q.SPECL [`a`] carry_set |> SPEC w)) end;
val jump = prove (``(pc:word64) + 28w + 44w = pc + 72w``,
  rewrite_tac [GSYM WORD_ADD_ASSOC, word_add_n2w] >> simp_tac std_ss []);
val shift_three = BBLAST_PROVE
  ``(word_ror (x:word64) 3 && 0xffffffffffffffffw) && 0x1fffffffffffffffw = x >>> 3``;
val small_shift = Q.prove (`!x:word64. w2n (x && 7w) MOD 64 = w2n (x && 7w)`,
  gen_tac >> `x && 7w <+ 64w : word64` by BBLAST_TAC >> fs [WORD_LO]);
fun flags n = let val w = wordsSyntax.mk_wordii (n, 64); val k = rhs (concl (EVAL ``-^w``)) in
  BBLAST_PROVE ``if ^w <+ (a:word64) then ^w <=+ a /\ a + ^k <> 0w
    else ~(^w <=+ a) /\ a + ^k <> 0w \/ ^w <=+ a /\ a + ^k = 0w`` end;
fun refill (n, code_def, returns_def) = let
    val code = kernel {code_def = code_def, returns_def = returns_def, size = 88, jumps = [jump],
      rewrites = [carry_immediate n, GSYM swap_def, shift_three], replaced = [("f86e686f", step_f86e686f)]}
    val limit = wordsSyntax.mk_wordii (n, 64)
    val (c, r) = (#code code, #returns code)
  in prove (``!s gap used cursor.
    ym_environment s /\ ~s.SCTLR_EL1.A /\ EVERY (ym_word s.MEM s.PC) ^c /\
    aligned 3 (s.REG 0w) /\ aligned 3 (s.REG 1w) /\ aligned 3 (s.REG 2w) /\
    (!x. ym_region s.PC 88 x ==> ~ym_region (s.REG 0w) 8 x /\ ~ym_region (s.REG 1w) 8 x /\
       ~ym_region (s.REG 2w) 8 x) /\
    mem_dword s.MEM (s.REG 0w) = gap /\ mem_dword s.MEM (s.REG 1w) = used /\
    mem_dword s.MEM (s.REG 2w) = cursor ==>
    ?k t. ym_steps ^c ^r s.PC k s t /\ t.PC = s.REG 30w /\ ym_preserved s t /\
      t.MEM = put_dword (put_dword (put_dword s.MEM
        (s.REG 0w) (if ^limit <+ used then refill_word gap
           (swap (mem_dword s.MEM (s.REG 3w + (cursor + used) >>> 3))) (cursor + used) else gap))
        (s.REG 1w) (if ^limit <+ used then 0w else used))
        (s.REG 2w) (if ^limit <+ used then cursor + used else cursor)``,
  rpt strip_tac >> start >> mp_tac (Q.INST [`a` |-> `used`] (flags n)) >>
  Cases_on `^limit <+ used` >> asm_rewrite_tac [] >> strip_tac
  >| [run_to code (0, 72), run_to code (0, 28) >> run_to code (72, 72),
      run_to code (0, 28) >> run_to code (72, 72)] >>
  keep code >> run_to code (76, 76) >> keep code >>
  run_to code (80, 80) >> keep code >> run_to code (84, 84) >>
  RULE_ASSUM_TAC (REWRITE_RULE [markerTheory.Abbrev_def]) >>
  asm_simp_tac run_ss [ym_preserved_def, APPLY_UPDATE_THM, refill_word_def, small_shift])
  end;
end
