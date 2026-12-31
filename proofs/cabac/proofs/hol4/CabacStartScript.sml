open HolKernel Parse boolLib bossLib arithmeticTheory listTheory pairTheory wordsTheory wordsLib integerTheory integer_wordTheory intLib;
open YugoTypesTheory YugoExportTheory YugoExecTheory YugoExecLibTheory;
open CabacSpecTheory CabacInitSpecTheory CabacAlgTheory CabacStreamTheory CabacReferenceTheory CabacCacheTheory;
open CabacEngineRefillTheory CabacBypassTheory CabacReadTheory;
val _ = new_theory "CabacStart";
val _ = intLib.deprecate_int ();
val flip = rpt gen_tac >> rewrite_tac [FST, SND] >> MATCH_ACCEPT_TAC EQ_SYM_EQ;

Definition valid_decoder_def:
  valid_decoder d <=> 256 <= d.range /\ d.range < 512 /\ d.offset < d.range
End
Theorem start_word:
  !k. k < 512 ==> w2n ((n2w k : word64) << 32) = k * 2 ** 32
Proof
  rpt strip_tac >> rewrite_tac [WORD_MUL_LSL, word_mul_n2w, w2n_n2w, dimword_64] >>
  `4294967296 * k < 18446744073709551616` by decide_tac >> asm_simp_tac std_ss [] >> decide_tac
QED
Theorem initial_reads:
  !data p. p + 9 <= 8 * LENGTH data ==>
    engine_reads data (y_cabac_2eEngine_mk 510w (n2w (bits_value (stream data) p 9) << 32) 0w) (p + 9) (initial_decoder (stream data) p)
Proof
  rpt strip_tac >> rewrite_tac [engine_reads_def] >> qexists_tac `0` >>
  `bits_value (stream data) p 9 < 512` by (assume_tac (Q.SPECL [`9`, `stream data`, `p`] bits_value_bound) >> full_simp_tac std_ss []) >>
  asm_simp_tac bool_ss [engine_has_def, engine_fields, initial_decoder_def, start_word, cached_def, SUB_0, ADD_CLAUSES] >>
  asm_simp_tac (srw_ss()) [bits_value_def] >> match_mp_tac MULT_DIV >> decide_tac
QED
Theorem initial_valid:
  !bits p. bits_value bits p 9 < 510 ==> valid_decoder (initial_decoder bits p)
Proof
  simp [valid_decoder_def, initial_decoder_def]
QED
Theorem start_decodes:
  !data e p. p < 2 ** 63 /\ LENGTH data < 2 ** 60 ==>
    if p + 9 <= 8 * LENGTH data then
      if allowed_start (stream data) p then
        ?e'. (!r. y_cabac_2eEngine_2estart_exec_runs e data (n2w p) r <=>
                  r = (y_Result_3c_28_29_2c_20i32_3e_c0 y_tuple_28_29_mk, e', n2w (p + 9))) /\
             engine_reads data e' (p + 9) (initial_decoder (stream data) p) /\ valid_decoder (initial_decoder (stream data) p)
      else ?e'. !r. y_cabac_2eEngine_2estart_exec_runs e data (n2w p) r <=> r = (y_Result_3c_28_29_2c_20i32_3e_c1 0xFFFFFFEAw, e', n2w (p + 9))
    else ?e'. !r. y_cabac_2eEngine_2estart_exec_runs e data (n2w p) r <=> r = (y_Result_3c_28_29_2c_20i32_3e_c1 0xFFFFFFEAw, e', n2w p)
Proof
  rpt strip_tac >> qabbrev_tac `off = bits_value (stream data) p 9` >>
  `off < 512` by (qunabbrev_tac `off` >> assume_tac (Q.SPECL [`9`, `stream data`, `p`] bits_value_bound) >> full_simp_tac std_ss []) >>
  `allowed_start (stream data) p <=> off < 510` by (qunabbrev_tac `off` >> rewrite_tac [allowed_start_def] >> pop_assum mp_tac >> rpt (pop_assum kall_tac) >> decide_tac) >>
  `ygx_value F (1w : word32) <> ygx_value F (0w : word32)` by EVAL_TAC >>
  `9 <= 32n /\ off < 2 ** 63 /\ 510n < 2 ** 63 /\ 32n < 64` by (simp_tac std_ss [] >> decide_tac) >>
  qspecl_then [`data`, `p`, `9`] mp_tac read_runs >> asm_rewrite_tac [] >> strip_tac >>
  Cases_on `p + 9 <= 8 * LENGTH data` >> full_simp_tac bool_ss [] >>
  asm_simp_tac bool_ss [DB.fetch "YugoExport" "y_cabac_2eEngine_2estart_exec_runs_eq", ygx_result_11, FST, SND, UNWIND_THM1, UNWIND_THM2,
    TypeBase.case_def_of ``:y_Result_3ci64_2c_20i32_3e``, DB.fetch "YugoTypes" "y_tuple_28i32_3b_29_field_0_def",
    DB.fetch "YugoTypes" "y_tuple_28i32_3b_29_f0_def", TypeBase.case_def_of ``:y_tuple_28i32_3b_29``,
    DB.fetch "YugoTypes" "y_tuple_28i64_3b_29_field_0_def", DB.fetch "YugoTypes" "y_tuple_28i64_3b_29_f0_def",
    TypeBase.case_def_of ``:y_tuple_28i64_3b_29``, count_64, shift_left, compares, engine_fields]
  >- (Cases_on `off < 510` >> asm_rewrite_tac []
      >- (          qexists_tac `y_cabac_2eEngine_mk 510w (n2w off << 32) 0w` >> conj_tac >- flip >> qunabbrev_tac `off` >>
          asm_simp_tac bool_ss [initial_reads, initial_valid]) >>
      qexists_tac `y_cabac_2eEngine_mk 510w (n2w off << 32) 0w` >> flip) >>
  qexists_tac `y_cabac_2eEngine_mk 510w (y_cabac_2eEngine_field_offset_5f e) 0w` >> flip
QED
val _ = export_theory();
