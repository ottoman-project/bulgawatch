open HolKernel Parse boolLib bossLib arithmeticTheory listTheory wordsTheory wordsLib blastLib;
open combinTheory pairTheory alignmentTheory arm8Theory arm8_stepTheory;
open YugoArm8Theory YugoArm8StepsTheory MachineTheory CabacScanFrameTheory CabacValuesTheory MachineRunLib;
val _ = new_theory "CabacScanGlue";
val halved = BBLAST_PROVE
  ``(word_ror (x:word64) 1 && 0xffffffffffffffffw) && 0x7fffffffffffffffw = x >>> 1``;
val two = CONV_RULE (LAND_CONV (REWRITE_CONV [EVAL ``w2n (~2w:word64)``])) (SPEC ``2w:word64`` (SPEC ``a:word64`` carry_set)) |> GEN ``a:word64``;
val code = kernel {code_def = y_scan_2escan_arm8_code_def, returns_def = y_scan_2escan_arm8_returns_def,
  size = 720, replaced = [], rewrites = [halved, two], jumps = map jump
  [(0x34, 0x1c8), (0xdc, 0x128), (0x124, 0x2b4), (0x170, 0x1bc), (0x1b8, 0x2b4), (0x1c4, 0x2c),
   (0x1c8, 0x2a8), (0x254, 0x2a0), (0x29c, 0x2b4), (0x2ac, 0x2b4)]};
val (c, r) = (#code code, #returns code);
val num = numSyntax.term_of_int;
fun glue (name, runs, target, condition, changed, facts) = let
    val at = fst (hd runs)
  in save_thm (name, prove (``!s pc post.
    ready pc s /\ s.PC = pc + n2w ^(num at) /\ ^condition s /\
    (!t. ready pc t /\ t.PC = pc + n2w ^(num target) /\ frame ^changed s t /\ t.MEM = s.MEM /\ ^facts s t ==>
         ?k u. ym_steps ^c ^r pc k t u /\ post u) ==>
    ?k u. ym_steps ^c ^r pc k s u /\ post u``,
  simp_tac bool_ss [] >>
  rpt strip_tac >> qpat_x_assum `ready _ _` (strip_assume_tac o REWRITE_RULE [ready_def]) >>
  start_at at >> EVERY (map (run_to code) runs) >>
  RULE_ASSUM_TAC (REWRITE_RULE [markerTheory.Abbrev_def]) >>
  first_x_assum match_mp_tac >>
  asm_simp_tac run_ss [ready_def, frame_def, APPLY_UPDATE_THM, MEM, DE_MORGAN_THM])) end;
val none = ``[] : word5 list``;
val nothing = ``\(s:arm8_state) (t:arm8_state). T``;
val one = ``\s:arm8_state. word_bit 16 (w2w (s.REG 1w) : word32)``;
val zero = ``\s:arm8_state. ~word_bit 16 (w2w (s.REG 1w) : word32)``;
val marked = ``\s t:arm8_state. t.REG 12w = s.REG 12w || s.REG 16w``;
val moved = ``\s t:arm8_state. t.REG 16w = s.REG 16w >>> 1 /\ t.REG 15w = s.REG 15w + 1w``;
val left = ``\s t:arm8_state. t.REG 17w = s.REG 13w - s.REG 15w``;
val results = map glue [
  ("more_pairs", [(0x2c, 0x34)], 0x38, ``\s:arm8_state. 2w <=+ s.REG 13w - s.REG 15w``, ``[17w] : word5 list``, left),
  ("no_pairs", [(0x2c, 0x34)], 0x1c8, ``\s:arm8_state. ~(2w <=+ s.REG 13w - s.REG 15w)``, ``[17w] : word5 list``, left),
  ("one_left", [(0x1c8, 0x1c8)], 0x1cc, ``\s:arm8_state. s.REG 17w <> 0w``, none, nothing),
  ("none_left", [(0x1c8, 0x1c8), (0x2a8, 0x2ac)], 0x2b4, ``\s:arm8_state. s.REG 17w = 0w``, ``[12w] : word5 list``, marked),
  ("first_significant", [(0xdc, 0xe0)], 0xe4, one, ``[12w] : word5 list``, marked),
  ("first_insignificant", [(0xdc, 0xdc), (0x128, 0x12c)], 0x130, zero, ``[15w; 16w] : word5 list``, moved),
  ("first_last", [(0x124, 0x124)], 0x2b4, one, none, nothing),
  ("first_not_last", [(0x124, 0x12c)], 0x130, zero, ``[15w; 16w] : word5 list``, moved),
  ("second_significant", [(0x170, 0x174)], 0x178, one, ``[12w] : word5 list``, marked),
  ("second_insignificant", [(0x170, 0x170), (0x1bc, 0x1c4)], 0x2c, zero, ``[15w; 16w] : word5 list``, moved),
  ("second_last", [(0x1b8, 0x1b8)], 0x2b4, one, none, nothing),
  ("second_not_last", [(0x1b8, 0x1c4)], 0x2c, zero, ``[15w; 16w] : word5 list``, moved),
  ("third_significant", [(0x254, 0x258)], 0x25c, one, ``[12w] : word5 list``, marked),
  ("third_insignificant", [(0x254, 0x254), (0x2a0, 0x2ac)], 0x2b4, zero, ``[12w; 15w; 16w] : word5 list``,
    ``\s t:arm8_state. t.REG 12w = s.REG 12w || s.REG 16w >>> 1``),
  ("third_last", [(0x29c, 0x29c)], 0x2b4, one, none, nothing),
  ("third_not_last", [(0x29c, 0x2ac)], 0x2b4, zero, ``[12w; 15w; 16w] : word5 list``,
    ``\s t:arm8_state. t.REG 12w = s.REG 12w || s.REG 16w >>> 1``)];
val _ = export_theory();
