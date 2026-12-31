open HolKernel Parse boolLib bossLib arithmeticTheory listTheory wordsTheory wordsLib blastLib;
open combinTheory pairTheory alignmentTheory arm8Theory arm8_stepTheory;
open YugoArm8Theory YugoArm8StepsTheory MachineTheory UnalignedTheory CabacScanFrameTheory MachineRunLib;
val _ = new_theory "CabacScanLoad";
Theorem index_value:
  !x:word64. ExtendValue (x, ExtendType_UXTW, 3) = w2w (w2w x : word32) << 3
Proof
  gen_tac >>
  simp [ExtendValue_def, Extend_def, bitstringTheory.shiftl_replicate_F, bitstringTheory.replicate_def] >>
  BBLAST_TAC >>
  simp [bitstringTheory.testbit_el, bitstringTheory.testbit_geq_len, bitstringTheory.length_field,
    bitstringTheory.el_field, bitstringTheory.el_w2v, bitstringTheory.testbit, rich_listTheory.EL_APPEND1,
    rich_listTheory.EL_APPEND2]
QED
Theorem index_aligned:
  !(a:word64) (x:word32). aligned 3 (a + w2w x << 3) <=> aligned 3 a
Proof
  rewrite_tac [aligned_extract] >> BBLAST_TAC
QED
Theorem byte_index:
  !x:word8. w2w (w2w x : word64) : word32 = w2w x /\ w2w (w2w x : word32) : word64 = w2w x
Proof
  gen_tac >> conj_tac >> BBLAST_TAC
QED
Theorem pair_valid:
  !(a:word8) (b:word8) (c:word8) (d:word8). ~word_bit 7 a /\ ~word_bit 7 b /\ ~word_bit 7 c /\ ~word_bit 7 d ==>
    let l = w2w ((b @@ a) : word16) : word64; m = w2w ((d @@ c) : word16) : word64;
        v = w2w ((w2w l || w2w m) : word32) : word64 in
      ~word_bit 7 (w2w (w2w ((w2w v || (w2w v >>> 8)) : word32) : word64) : word32)
Proof
  rewrite_tac [LET_THM] >> BETA_TAC >> BBLAST_TAC
QED
Theorem pair_split:
  !(a:word8) (b:word8). let v = w2w ((b @@ a) : word16) : word64 in
    w2w (((word_ror (w2w v : word32) 8 && 0xffffffffw) && 0xffffffw) : word32) = w2w b : word64 /\
    w2w (((w2w v : word32) && 0xffw) : word32) = w2w a : word64
Proof
  rewrite_tac [LET_THM] >> BETA_TAC >> BBLAST_TAC
QED
Theorem single_valid:
  !(a:word8) (c:word8). ~word_bit 7 a /\ ~word_bit 7 c ==>
    ~word_bit 7 (w2w (w2w ((w2w (w2w a : word64) || w2w (w2w c : word64)) : word32) : word64) : word32)
Proof
  BBLAST_TAC
QED
val code = kernel {code_def = y_scan_2escan_arm8_code_def, returns_def = y_scan_2escan_arm8_returns_def,
  size = 720, jumps = [index_aligned], rewrites = [index_value, mem_half_def, byte_index],
  replaced = [("786f6855", step_786f6855), ("786f69d4", step_786f69d4)]};
val (c, r) = (#code code, #returns code);
Theorem load_pair:
  !s pc post a b c d.
    ready pc s /\ s.PC = pc + 0x68w /\ aligned 3 (s.REG 6w) /\
    s.MEM (s.REG 2w + s.REG 15w) = a /\ s.MEM (s.REG 2w + s.REG 15w + 1w) = b /\
    s.MEM (s.REG 14w + s.REG 15w) = c /\ s.MEM (s.REG 14w + s.REG 15w + 1w) = d /\
    ~word_bit 7 a /\ ~word_bit 7 b /\ ~word_bit 7 c /\ ~word_bit 7 d /\
    (!t. ready pc t /\ t.PC = pc + 0x9cw /\ frame [1w; 5w; 7w; 19w; 20w; 21w; 22w; 23w] s t /\ t.MEM = s.MEM /\
         t.REG 1w = mem_dword s.MEM (s.REG 6w + w2w a << 3) /\
         t.REG 7w = mem_dword s.MEM (s.REG 6w + w2w b << 3) /\
         t.REG 5w = mem_dword s.MEM (s.REG 6w + w2w c << 3) /\
         t.REG 19w = mem_dword s.MEM (s.REG 6w + w2w d << 3) ==>
         ?k u. ym_steps ^c ^r pc k t u /\ post u) ==>
    ?k u. ym_steps ^c ^r pc k s u /\ post u
Proof
  rpt strip_tac >> qpat_x_assum `ready _ _` (strip_assume_tac o REWRITE_RULE [ready_def]) >>
  start_at 0x68 >> run_to code (0x68, 0x74) >>
  `~word_bit 7 (w2w v116 : word32)` by
    (mp_tac (SIMP_RULE bool_ss [LET_THM] (Q.SPECL [`a`,`b`,`c`,`d`] pair_valid)) >> asm_rewrite_tac [] >>
     RULE_ASSUM_TAC (REWRITE_RULE [markerTheory.Abbrev_def]) >> asm_rewrite_tac []) >>
  run_to code (0x78, 0x88) >> run_to code (0x8c, 0x98) >>
  RULE_ASSUM_TAC (REWRITE_RULE [markerTheory.Abbrev_def]) >>
  first_x_assum match_mp_tac >>
  asm_simp_tac run_ss [ready_def, frame_def, APPLY_UPDATE_THM, MEM, DE_MORGAN_THM, byte_index,
    SIMP_RULE bool_ss [LET_THM] pair_split]
QED
Theorem load_single:
  !s pc post a c.
    ready pc s /\ s.PC = pc + 0x1fcw /\ aligned 3 (s.REG 6w) /\
    s.MEM (s.REG 2w + s.REG 15w) = a /\ s.MEM (s.REG 14w + s.REG 15w) = c /\
    ~word_bit 7 a /\ ~word_bit 7 c /\
    (!t. ready pc t /\ t.PC = pc + 0x214w /\ frame [1w; 5w; 22w; 23w] s t /\ t.MEM = s.MEM /\
         t.REG 1w = mem_dword s.MEM (s.REG 6w + w2w a << 3) /\
         t.REG 5w = mem_dword s.MEM (s.REG 6w + w2w c << 3) ==>
         ?k u. ym_steps ^c ^r pc k t u /\ post u) ==>
    ?k u. ym_steps ^c ^r pc k s u /\ post u
Proof
  rpt strip_tac >> qpat_x_assum `ready _ _` (strip_assume_tac o REWRITE_RULE [ready_def]) >>
  start_at 0x1fc >> run_to code (0x1fc, 0x204) >>
  `~word_bit 7 (w2w v516 : word32)` by
    (mp_tac (Q.SPECL [`a`,`c`] single_valid) >> asm_rewrite_tac [] >>
     RULE_ASSUM_TAC (REWRITE_RULE [markerTheory.Abbrev_def]) >> asm_rewrite_tac [byte_index]) >>
  run_to code (0x208, 0x210) >>
  RULE_ASSUM_TAC (REWRITE_RULE [markerTheory.Abbrev_def]) >>
  first_x_assum match_mp_tac >>
  asm_simp_tac run_ss [ready_def, frame_def, APPLY_UPDATE_THM, MEM, DE_MORGAN_THM, byte_index]
QED
val _ = export_theory();
