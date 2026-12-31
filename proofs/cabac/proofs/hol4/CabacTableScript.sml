open HolKernel Parse boolLib bossLib arithmeticTheory listTheory rich_listTheory wordsTheory wordsLib;
open CabacSpecTheory CabacStepTheory CabacRowsTheory;
val _ = new_theory "CabacTable";

Definition row_check_def:
  row_check p v <=>
    let model = EL (2 * p + v) cabac_rows; c = <| pStateIdx := p; valMPS := v |> in
      word_ror model (8 * 0) && 0x7f80000000000000w = n2w (lps_of c 0 * 2 ** 55) /\
      word_ror model (8 * 1) && 0x7f80000000000000w = n2w (lps_of c 1 * 2 ** 55) /\
      word_ror model (8 * 2) && 0x7f80000000000000w = n2w (lps_of c 2 * 2 ** 55) /\
      word_ror model (8 * 3) && 0x7f80000000000000w = n2w (lps_of c 3 * 2 ** 55) /\
      w2w (word_ror model 23) = context_byte (after_mps c) /\
      (word_bit 16 (word_ror model 23) <=> v = 1) /\
      w2w (word_ror model 31) = context_byte (after_lps c) /\
      (word_bit 16 (word_ror model 31) <=> v = 0)
End
(* One row at a time: EVAL would otherwise work on an unknown row first. *)
val rows = List.tabulate (64, fn p => let
    val n = numSyntax.term_of_int p
    val th = EQT_ELIM (EVAL ``row_check ^n 0 /\ row_check ^n 1``)
    (* HOL4's proof-recording kernel would keep every step of the calculation. *)
  in Thm.delete_proof th; th end);
Theorem all_rows:
  EVERY (\p. row_check p 0 /\ row_check p 1) (COUNT_LIST 64)
Proof
  CONV_TAC (RAND_CONV EVAL) >>
  rpt (CONV_TAC (REWR_CONV (CONJUNCT2 EVERY_DEF)) >> conj_tac
    >- (BETA_TAC >> MAP_FIRST ACCEPT_TAC rows)) >>
  rewrite_tac [EVERY_DEF]
QED
Theorem shipped_rows:
  !c. c.pStateIdx < 64 /\ c.valMPS < 2 ==>
    row_for (EL (w2n (context_byte c)) cabac_rows) c
Proof
  rpt strip_tac >>
  mp_tac (REWRITE_RULE [EVERY_MEM, MEM_COUNT_LIST] all_rows) >>
  disch_then (qspec_then `c.pStateIdx` mp_tac) >> asm_simp_tac std_ss [] >> strip_tac >>
  `row_check c.pStateIdx c.valMPS` by
    (`c.valMPS = 0 \/ c.valMPS = 1` by decide_tac >> asm_rewrite_tac []) >>
  `w2n (context_byte c) = 2 * c.pStateIdx + c.valMPS` by
    (simp [context_byte_def]) >>
  `<| pStateIdx := c.pStateIdx; valMPS := c.valMPS |> = c` by
    simp [context_component_equality] >>
  pop_assum mp_tac >> pop_assum mp_tac >> pop_assum mp_tac >>
  simp_tac bool_ss [row_check_def, LET_THM] >> rpt strip_tac >>
  full_simp_tac bool_ss [EVERY_DEF, row_for_def] >>
  rpt strip_tac >> `q = 0 \/ q = 1 \/ q = 2 \/ q = 3` by decide_tac >> asm_rewrite_tac []
QED
val _ = export_theory();
