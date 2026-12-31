(* HOL4's step library runs a load only at an aligned address. The model, like the processor, also
   allows any address while SCTLR_EL1.A is clear. *)
open HolKernel Parse boolLib bossLib arithmeticTheory listTheory wordsTheory wordsLib;
open state_transformerTheory alignmentTheory arm8Theory arm8_stepTheory utilsLib arm8Lib;
val _ = new_theory "Unaligned";
val _ = List.app (fn f => f ()) [numLib.temp_prefer_num, wordsLib.prefer_word];

Theorem unchecked:
  !s:arm8_state address size. s.PSTATE.EL = 0w /\ ~s.SCTLR_EL1.A ==>
    CheckAlignment (address, size, AccType_NORMAL, F) s = s
Proof
  rpt strip_tac >> asm_rewrite_tac [CheckAlignment_def, SCTLR_def, TranslationRegime_def] >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >> asm_simp_tac (srw_ss()) [SCTLR_def, TranslationRegime_def]
QED
fun datatype_thms thms = thms @ [utilsLib.mk_cond_rand_thms [pairSyntax.fst_tm],
  GSYM mem_half_def, GSYM mem_word_def, GSYM mem_dword_def] @
  utilsLib.datatype_rewrites true "arm8" ["arm8_state"];
val mem8 = hd (utilsLib.STEP (datatype_thms, ``s:arm8_state``)
  [Mem_def, BigEndian_rwt, ASSUME ``CheckAlignment (address:word64, 8n, AccType_NORMAL, F) s = s``,
   WORD_ADD_0, FOR_def, BIND_DEF, APPEND_NIL, bitstringTheory.v2w_w2v, concat16, concat32, concat64]
  [] [] ``Mem (address, 8, AccType_NORMAL) : arm8_state -> word64 # arm8_state``);
Theorem load_anywhere:
  !s:arm8_state address. s.PSTATE.EL = 0w /\ ~s.SCTLR_EL1.E0E /\ ~s.SCTLR_EL1.A ==>
    Mem (address, 8, AccType_NORMAL) s = (mem_dword s.MEM address, s)
Proof
  rpt strip_tac >> irule (DISCH_ALL mem8) >> asm_simp_tac bool_ss [unchecked]
QED
Theorem load_register:
  !s:arm8_state m n t. s.PSTATE.EL = 0w /\ ~s.SCTLR_EL1.E0E /\ ~s.SCTLR_EL1.A /\
    m <> 31w /\ n <> 31w /\ t <> 31w ==>
    dfn'LoadStoreRegister (3w:word64, F, MemOp_LOAD, F, m, ExtendType_UXTX, 0, n, t) s =
      s with REG := (t =+ mem_dword s.MEM (s.REG n + s.REG m)) s.REG
Proof
  rpt strip_tac >>
  asm_simp_tac std_ss [DB.fetch "arm8" "dfn'LoadStoreRegister_def", LoadStoreSingle_def,
    ExtendReg_def, ExtendValue_0, X_rwt, write'X_rwt, load_anywhere, word_len_def, dimindex_64,
    ExtendWord_def, w2w_id, LET_THM] >>
  asm_simp_tac (srw_ss()) [load_anywhere, X_rwt, write'X_rwt, ExtendValue_0, ExtendWord_def]
QED
val mem2 = hd (utilsLib.STEP (datatype_thms, ``s:arm8_state``)
  [Mem_def, BigEndian_rwt, ASSUME ``CheckAlignment (address:word64, 2n, AccType_NORMAL, F) s = s``,
   WORD_ADD_0, FOR_def, BIND_DEF, APPEND_NIL, bitstringTheory.v2w_w2v, concat16, concat32, concat64]
  [] [] ``Mem (address, 2, AccType_NORMAL) : arm8_state -> word16 # arm8_state``);
Theorem load_half_anywhere:
  !s:arm8_state address. s.PSTATE.EL = 0w /\ ~s.SCTLR_EL1.E0E /\ ~s.SCTLR_EL1.A ==>
    Mem (address, 2, AccType_NORMAL) s = (mem_half s.MEM address, s)
Proof
  rpt strip_tac >> irule (DISCH_ALL mem2) >> asm_simp_tac bool_ss [unchecked]
QED
Theorem widened:
  !x:word16. w2w (w2w x : word32) = w2w x : word64
Proof
  blastLib.BBLAST_TAC
QED
Theorem load_half_register:
  !s:arm8_state m n t. s.PSTATE.EL = 0w /\ ~s.SCTLR_EL1.E0E /\ ~s.SCTLR_EL1.A /\
    m <> 31w /\ n <> 31w /\ t <> 31w ==>
    dfn'LoadStoreRegister (1w:word16, T, MemOp_LOAD, F, m, ExtendType_UXTX, 0, n, t) s =
      s with REG := (t =+ w2w (mem_half s.MEM (s.REG n + s.REG m))) s.REG
Proof
  rpt strip_tac >>
  asm_simp_tac std_ss [DB.fetch "arm8" "dfn'LoadStoreRegister_def", LoadStoreSingle_def,
    ExtendReg_def, ExtendValue_0, X_rwt, write'X_rwt, load_half_anywhere, word_len_def, dimindex_16,
    ExtendWord_def, w2w_id, LET_THM] >>
  asm_simp_tac (srw_ss()) [load_half_anywhere, X_rwt, write'X_rwt, ExtendValue_0, ExtendWord_def, widened]
QED
val cs = arm8Lib.arm8_compset [];
val _ = bitstringLib.add_bitstring_compset cs;
val decode = computeLib.CBV_CONV cs THENC DEPTH_CONV bitstringLib.v2w_n2w_CONV THENC EVAL;
Theorem fetched:
  !s:arm8_state. aligned 2 s.PC /\ s.PSTATE.EL = 0w /\ ~s.SCTLR_EL1.E0E ==>
    Fetch (s with branch_hint := NONE) = (mem_word s.MEM s.PC, s with branch_hint := NONE)
Proof
  rpt strip_tac >> rewrite_tac [Fetch_def] >> CONV_TAC (DEPTH_CONV BETA_CONV) >>
  `Mem ((s with branch_hint := NONE).PC,4,AccType_IFETCH) (s with branch_hint := NONE) =
    (mem_word (s with branch_hint := NONE).MEM (s with branch_hint := NONE).PC, s with branch_hint := NONE)` by
    (irule (GEN_ALL (DISCH_ALL mem4)) >> asm_simp_tac (srw_ss()) []) >>
  asm_simp_tac (srw_ss()) []
QED
fun step (name, bytes, result) = let
    val word = foldr (fn (b, n) => Arbnum.+ (Arbnum.* (n, Arbnum.fromInt 256), Arbnum.fromInt b)) Arbnum.zero bytes
    val word = wordsSyntax.mk_wordi (word, 32)
    val [b0, b1, b2, b3] = map (fn b => wordsSyntax.mk_wordii (b, 8)) bytes
    val decoded = decode ``Decode ^word``
  in save_thm (name, prove (``!s:arm8_state. aligned 2 s.PC /\ s.exception = NoException /\ s.PSTATE.EL = 0w /\
      ~s.SCTLR_EL1.E0E /\ ~s.SCTLR_EL1.A /\
      s.MEM (s.PC + 2w) = ^b2 /\ s.MEM (s.PC + 3w) = ^b3 /\ s.MEM (s.PC + 1w) = ^b1 /\ s.MEM s.PC = ^b0 ==>
      NextStateARM8 s = SOME (s with <| PC := s.PC + 4w; REG := ^result; branch_hint := NONE |>)``,
    rpt strip_tac >>
    `mem_word s.MEM s.PC = ^word` by (asm_rewrite_tac [mem_word_def] >> EVAL_TAC) >>
    asm_simp_tac (srw_ss()) [NextStateARM8_def, Next_def, fetched, decoded, Run_def, load_register,
      load_half_register, LET_THM])) end;
val step_f86e686f = step ("step_f86e686f", [0x6f, 0x68, 0x6e, 0xf8],
  ``(15w =+ mem_dword s.MEM (s.REG 3w + s.REG 14w)) s.REG``);
val step_f8746895 = step ("step_f8746895", [0x95, 0x68, 0x74, 0xf8],
  ``(21w =+ mem_dword s.MEM (s.REG 4w + s.REG 20w)) s.REG``);
val step_f8776896 = step ("step_f8776896", [0x96, 0x68, 0x77, 0xf8],
  ``(22w =+ mem_dword s.MEM (s.REG 4w + s.REG 23w)) s.REG``);
val step_786f6855 = step ("step_786f6855", [0x55, 0x68, 0x6f, 0x78],
  ``(21w =+ w2w (mem_half s.MEM (s.REG 2w + s.REG 15w))) s.REG``);
val step_786f69d4 = step ("step_786f69d4", [0xd4, 0x69, 0x6f, 0x78],
  ``(20w =+ w2w (mem_half s.MEM (s.REG 14w + s.REG 15w))) s.REG``);
val _ = export_theory();
