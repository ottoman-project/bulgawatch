open HolKernel Parse boolLib bossLib arithmeticTheory listTheory pairTheory wordsTheory wordsLib intLib;
open YugoTypesTheory YugoExportTheory YugoExecTheory YugoExecLibTheory YugoArm8Theory;
open CabacSpecTheory CabacScanSpecTheory CabacAlgTheory CabacStreamTheory CabacCorrectTheory CabacScanFrameTheory CabacScanCorrectTheory;
open CabacWindowBypassTheory CabacBypassTheory CabacStartTheory CabacRestTheory CabacHandoverTheory;
val _ = new_theory "CabacScanHandover";
val _ = intLib.deprecate_int ();

Definition from_byte_def:
  from_byte d = <| range := d.range; offset := d.offset; position := d.position MOD 8 |>
End
Theorem from_byte_moved:
  !d. moved (8 * (d.position DIV 8)) (from_byte d) = d
Proof
  gen_tac >> assume_tac (Q.SPEC `d.position` (MATCH_MP DIVISION (DECIDE ``0 < 8n``))) >>
  simp_tac (srw_ss()) [moved_def, from_byte_def, DB.fetch "CabacSpec" "decoder_component_equality"] >> decide_tac
QED
Theorem bits_rest:
  !n k p data. bits_value (stream (DROP k data)) p n = bits_value (stream data) (8 * k + p) n
Proof
  Induct >> asm_rewrite_tac [bits_value_def, bit_at_def, stream_rest, ADD_ASSOC]
QED
Theorem window_rest:
  !data k r g u off p. window (stream (DROP k data)) r g u off p <=> window (stream data) r g u off (8 * k + p)
Proof
  rewrite_tac [window_def, bits_rest]
QED
Theorem window_to_scan:
  !data w d. window_has data w d 0 /\ valid_decoder d ==>
    reads (stream (DROP (d.position DIV 8) data)) (from_byte d)
      (w2w (y_avc_5fcabac_5fscan_2eResidualWindow_field_range w) << 55) (y_avc_5fcabac_5fscan_2eResidualWindow_field_gap w) 0
Proof
  rewrite_tac [window_has_def, window_reads_def, valid_decoder_def] >> rpt strip_tac >> drule_all high_word >> strip_tac >>
  `(from_byte d).range = d.range /\ (from_byte d).offset = d.offset /\ 8 * (d.position DIV 8) + (from_byte d).position = d.position` by
    (assume_tac (Q.SPEC `d.position` (MATCH_MP DIVISION (DECIDE ``0 < 8n``))) >> simp_tac (srw_ss()) [from_byte_def] >> decide_tac) >>
  asm_rewrite_tac [reads_def, window_rest]
QED
Theorem range_down:
  !(x:word64) r. w2n x = r * 2 ** 55 /\ r < 512 ==> w2n (w2w (x >>> 55) : word32) = r
Proof
  rpt strip_tac >> `w2n (x >>> 55) = r` by
    (asm_rewrite_tac [w2n_lsr] >> match_mp_tac MULT_DIV >> simp_tac std_ss []) >>
  rewrite_tac [w2w_def, w2n_n2w, dimword_32] >> asm_rewrite_tac [] >> match_mp_tac LESS_MOD >> decide_tac
QED
Theorem scan_to_engine:
  !data k d x g u c e. reads (stream (DROP k data)) d x g (w2n u) /\ w2n u <= 55 /\ d.position = w2n c + w2n u /\
      w2n c + 55 <= 8 * LENGTH (DROP k data) /\ k <= LENGTH data ==>
    ?f. (!r. y_cabac_2eEngine_2eresume_5fresidual_5fwindow_exec_runs e (w2w (x >>> 55)) g u r <=> r = f) /\
        engine_reads data f (8 * k + d.position) (moved (8 * k) d)
Proof
  rewrite_tac [reads_def, LENGTH_DROP, window_rest] >> rpt strip_tac >> drule_all range_down >> strip_tac >>
  `8 * k + d.position + (55 - w2n u) <= 8 * LENGTH data` by
    (qpat_x_assum `d.position = _` mp_tac >> qpat_x_assum `w2n u <= 55` mp_tac >> qpat_x_assum `_ + 55 <= _` mp_tac >>
     qpat_x_assum `k <= _` mp_tac >> rpt (pop_assum kall_tac) >> decide_tac) >>
  qpat_x_assum `d.position = _` kall_tac >>
  qspecl_then [`data`, `e`, `w2w (x >>> 55)`, `g`, `w2n u`, `moved (8 * k) d`] mp_tac resume_decodes >>
  asm_rewrite_tac [moved_fields, n2w_w2n] >> strip_tac >>
  qexists_tac `f` >> asm_rewrite_tac [engine_reads_def] >> qexists_tac `MIN 32 (55 - w2n u)` >> first_assum ACCEPT_TAC
QED
Theorem significance_decodes:
  !data e p d contexts s w.
    engine_reads data e p d /\ valid_decoder d /\ LENGTH data < 2 ** 60 /\
    8 + (14 * (LENGTH contexts - 1) + 7) DIV 8 <= LENGTH data - p DIV 8 /\
    y_avc_5fcabac_5fscan_2eopen_5fwindow_exec_runs e data (n2w p) (w, n2w p) /\
    scan_placed s contexts (DROP (p DIV 8) data) /\ EVERY (\(a,b). context_ok a /\ context_ok b) contexts /\
    word_at s (s.REG 0w) 0 = w2w (y_avc_5fcabac_5fscan_2eResidualWindow_field_range w) << 55 /\
    word_at s (s.REG 0w) 1 = y_avc_5fcabac_5fscan_2eResidualWindow_field_gap w /\
    word_at s (s.REG 0w) 3 = n2w (p MOD 8) ==>
    ?k t flags d1 contexts1 f.
      read_significance (stream data) d contexts = (flags, d1, contexts1) /\
      ym_steps y_scan_2escan_arm8_code y_scan_2escan_arm8_returns s.PC k s t /\ t.PC = s.REG 30w /\ ym_preserved s t /\
      word_at t (s.REG 0w) 4 = flag_mask flags /\
      ym_view t.MEM (s.REG 2w) (MAP (\c. context_byte (FST c)) contexts1) /\
      ym_view t.MEM (lasts s) (MAP (\c. context_byte (SND c)) contexts1) /\
      (!r. y_cabac_2eEngine_2eresume_5fresidual_5fwindow_exec_runs e (w2w (word_at t (s.REG 0w) 0 >>> 55))
             (word_at t (s.REG 0w) 1) (word_at t (s.REG 0w) 2) r <=> r = f) /\
      engine_reads data f d1.position d1
Proof
  rpt strip_tac >> `d.position = p` by metis_tac [engine_reads_def, engine_has_def] >>
  qpat_x_assum `d.position = p` (SUBST_ALL_TAC o SYM) >>
  qabbrev_tac `k = d.position DIV 8` >>
  `d.position MOD 8 < 8 /\ k + 8 <= LENGTH data /\ k <= LENGTH data` by
    (conj_tac >- (match_mp_tac MOD_LESS >> decide_tac) >> qpat_x_assum `_ <= LENGTH data - k` mp_tac >>
     rpt (pop_assum kall_tac) >> decide_tac) >>
  `window_has data w d 0` by
    (qspecl_then [`data`, `e`, `d.position`, `d`] mp_tac open_window_decodes >> asm_rewrite_tac [] >>
     (impl_tac >- (qunabbrev_tac `k` >> first_assum ACCEPT_TAC) ORELSE ALL_TAC) >> strip_tac >>
     `(w, n2w d.position : word64) = (w', n2w d.position)` by metis_tac [] >> full_simp_tac bool_ss [PAIR_EQ]) >>
  `reads (stream (DROP k data)) (from_byte d) (w2w (y_avc_5fcabac_5fscan_2eResidualWindow_field_range w) << 55)
     (y_avc_5fcabac_5fscan_2eResidualWindow_field_gap w) 0` by
    (qunabbrev_tac `k` >> match_mp_tac window_to_scan >> asm_rewrite_tac []) >>
  `(from_byte d).position = d.position MOD 8` by simp_tac (srw_ss()) [from_byte_def] >>
  `w2n (n2w (d.position MOD 8) : word64) = d.position MOD 8` by
    (rewrite_tac [w2n_n2w, dimword_64] >> match_mp_tac LESS_MOD >> qpat_x_assum `_ MOD 8 < 8` mp_tac >> rpt (pop_assum kall_tac) >> decide_tac) >>
  qspecl_then [`s`, `contexts`, `DROP k data`, `from_byte d`] mp_tac scan_decodes >> asm_rewrite_tac [LENGTH_DROP] >>
  (impl_tac >- (
     `(d.position MOD 8 + 14 * (LENGTH contexts - 1)) DIV 8 <= (14 * (LENGTH contexts - 1) + 7) DIV 8` by
       (match_mp_tac DIV_LE_MONOTONE >> qpat_x_assum `_ MOD 8 < 8` mp_tac >> rpt (pop_assum kall_tac) >> decide_tac) >>
     pop_assum mp_tac >> qpat_x_assum `_ <= LENGTH data - k` mp_tac >> rpt (pop_assum kall_tac) >> decide_tac)) >>
  rewrite_tac [scan_decoded_def] >> strip_tac >>
  drule_all scan_to_engine >> disch_then (qspec_then `e` strip_assume_tac) >>
  qspecl_then [`contexts`, `8 * k`, `stream data`, `stream (DROP k data)`, `from_byte d`] mp_tac significance_moved >>
  asm_rewrite_tac [stream_rest] >> `moved (8 * k) (from_byte d) = d` by metis_tac [from_byte_moved] >>
  asm_simp_tac bool_ss [UNCURRY_DEF] >> strip_tac >>
  map_every qexists_tac [`k'`, `t`, `flags'`, `moved (8 * k) d'`, `contexts1`, `f`] >> rewrite_tac [moved_fields] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED
val _ = export_theory();
