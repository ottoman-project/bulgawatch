open HolKernel Parse boolLib bossLib arithmeticTheory listTheory pairTheory wordsTheory wordsLib;
open YugoTypesTheory YugoExportTheory;
open CabacSpecTheory CabacAlgTheory CabacStepTheory;
val _ = new_theory "CabacInterval";

val exported = DB.fetch "YugoExport" "y_cabac_2eEngine_2einterval_exec_runs_eq";
val tables = HOLset.listItems (HOLset.addList (empty_tmset, find_terms (fn t => length (fst (listSyntax.dest_list t)) = 256 handle HOL_ERR _ => false) (concl exported)));
fun starting n = valOf (List.find (fn t => wordsSyntax.uint_of_word (hd (fst (listSyntax.dest_list t))) = n) tables);
val lps_table_def = new_definition ("lps_table_def", mk_eq (mk_var ("lps_table", ``:word8 list``), starting 128));
val next_table_def = new_definition ("next_table_def", mk_eq (mk_var ("next_table", ``:word8 list``), starting 2));
val interval_eq = save_thm ("interval_eq", PURE_REWRITE_RULE [GSYM lps_table_def, GSYM next_table_def] exported);

fun calculated th = (Thm.delete_proof th; th);
Theorem lps_table_values:
  lps_table = FLAT (MAP (MAP n2w) range_tab_lps)
Proof
  rewrite_tac [lps_table_def, range_tab_lps_def] >> CONV_TAC (RAND_CONV (calculated o EVAL)) >> rewrite_tac []
QED
Definition next_row_def:
  next_row s t = [n2w (2 * trans_idx_mps s); n2w (2 * t + if s = 0 then 1 else 0);
                  n2w (2 * trans_idx_mps s + 1); n2w (2 * t + if s = 0 then 0 else 1)] : word8 list
End
Theorem next_table_values:
  next_table = FLAT (MAP2 next_row (COUNT_LIST 64) trans_idx_lps)
Proof
  rewrite_tac [next_table_def, trans_idx_lps_def] >> CONV_TAC (RAND_CONV (calculated o EVAL)) >> rewrite_tac []
QED
Theorem flat_rows:
  !rows s q. EVERY (\r. LENGTH r = 4) rows /\ s < LENGTH rows /\ q < 4 ==> EL (s * 4 + q) (FLAT rows) = EL q (EL s rows)
Proof
  Induct >- simp [] >> rpt gen_tac >> strip_tac >> full_simp_tac std_ss [EVERY_DEF, FLAT] >> Cases_on `s`
  >- asm_simp_tac std_ss [rich_listTheory.EL_APPEND1, EL, HD] >>
  `4 <= SUC n * 4 + q /\ SUC n * 4 + q - 4 = n * 4 + q` by decide_tac >>
  asm_simp_tac std_ss [rich_listTheory.EL_APPEND2, EL, TL] >> first_x_assum match_mp_tac >> full_simp_tac std_ss [LENGTH]
QED
Theorem table_lengths:
  LENGTH lps_table = 256 /\ LENGTH next_table = 256
Proof
  rewrite_tac [lps_table_def, next_table_def, LENGTH] >> simp_tac std_ss []
QED
Theorem lps_entry:
  !c q. c.pStateIdx < 64 /\ q < 4 ==> EL (c.pStateIdx * 4 + q) lps_table = n2w (lps_of c q)
Proof
  rpt strip_tac >>
  `LENGTH range_tab_lps = 64 /\ EVERY (\r. LENGTH r = 4) range_tab_lps` by EVAL_TAC >>
  `LENGTH (EL c.pStateIdx range_tab_lps) = 4` by (full_simp_tac std_ss [EVERY_EL]) >>
  `EVERY (\r. LENGTH r = 4) (MAP (MAP (n2w : num -> word8)) range_tab_lps)` by full_simp_tac std_ss [EVERY_MAP, LENGTH_MAP] >>
  rewrite_tac [lps_table_values] >> qspecl_then [`MAP (MAP (n2w : num -> word8)) range_tab_lps`, `c.pStateIdx`, `q`] mp_tac flat_rows >>
  asm_simp_tac std_ss [LENGTH_MAP, EL_MAP, lps_of_def]
QED
Theorem next_entry:
  !c. c.pStateIdx < 64 /\ c.valMPS < 2 ==>
    EL (2 * (2 * c.pStateIdx + c.valMPS)) next_table = context_byte (after_mps c) /\
    EL (2 * (2 * c.pStateIdx + c.valMPS) + 1) next_table = context_byte (after_lps c)
Proof
  gen_tac >> strip_tac >> qabbrev_tac `rows = MAP2 next_row (COUNT_LIST 64) trans_idx_lps` >>
  `LENGTH trans_idx_lps = 64 /\ LENGTH (COUNT_LIST 64) = 64` by (rewrite_tac [rich_listTheory.LENGTH_COUNT_LIST] >> EVAL_TAC) >>
  `LENGTH rows = 64` by asm_simp_tac std_ss [Abbr `rows`, LENGTH_MAP2, MIN_DEF] >>
  `!s. s < 64 ==> EL s rows = next_row s (EL s trans_idx_lps)` by
    (rpt strip_tac >> asm_simp_tac std_ss [Abbr `rows`, EL_MAP2, MIN_DEF, rich_listTheory.EL_COUNT_LIST]) >>
  `EVERY (\r. LENGTH r = 4) rows` by (asm_simp_tac std_ss [EVERY_EL] >> simp [next_row_def]) >>
  `2 * (2 * c.pStateIdx + c.valMPS) = c.pStateIdx * 4 + 2 * c.valMPS /\ 2 * c.valMPS < 4 /\ 2 * c.valMPS + 1 < 4` by decide_tac >>
  asm_rewrite_tac [next_table_values, GSYM ADD_ASSOC] >> asm_simp_tac std_ss [flat_rows] >>
  `c.valMPS = 0 \/ c.valMPS = 1` by decide_tac >> asm_simp_tac std_ss [next_row_def] >>
  Cases_on `c.pStateIdx = 0` >> asm_simp_tac (srw_ss()) [context_byte_def, after_mps_def, after_lps_def]
QED
(* Table 9-44 leaves at least 128 to the more probable symbol, so one shift is enough for it. *)
Theorem small_lps:
  !c. c.pStateIdx < 64 ==> lps_of c 0 <= 128 /\ lps_of c 1 <= 176
Proof
  gen_tac >> strip_tac >>
  `LENGTH range_tab_lps = 64 /\ EVERY (\r. EL 0 r <= 128 /\ EL 1 r <= 176) range_tab_lps` by EVAL_TAC >>
  pop_assum mp_tac >> asm_simp_tac bool_ss [EVERY_EL, lps_of_def]
QED
Theorem mps_left:
  !c r. c.pStateIdx < 64 /\ 256 <= r /\ r < 512 ==>
    let l = lps_of c ((r DIV 64) MOD 4) in 2 <= l /\ l <= 240 /\ l + 128 <= r
Proof
  rpt strip_tac >> rewrite_tac [LET_THM] >> BETA_TAC >> imp_res_tac small_lps >>
  strip_assume_tac (Q.SPEC `r` (MATCH_MP DIVISION (DECIDE ``0 < 64n``))) >> qabbrev_tac `h = r DIV 64` >>
  `h = 4 \/ h = 5 \/ h = 6 \/ h = 7` by decide_tac >> pop_assum SUBST_ALL_TAC >>
  `!q. q < 4 ==> 2 <= lps_of c q /\ lps_of c q <= 240` by metis_tac [lps_bounds] >>
  first_assum (qspec_then `0` mp_tac) >> first_assum (qspec_then `1` mp_tac) >>
  first_assum (qspec_then `2` mp_tac) >> first_x_assum (qspec_then `3` mp_tac) >>
  simp_tac std_ss [] >> rpt strip_tac >> decide_tac
QED
Theorem lps_shift:
  !l. 2 <= l /\ l <= 240 ==> LOG2 l <= 7 /\ 1 <= LOG2 l /\ 256 <= l * 2 ** (8 - LOG2 l) /\ l * 2 ** (8 - LOG2 l) < 512
Proof
  gen_tac >> strip_tac >>
  `?k. 1 <= k /\ k <= 7 /\ 2 ** k <= l /\ l < 2 ** SUC k` by
    (Cases_on `l < 4` >- (qexists_tac `1` >> simp []) >> Cases_on `l < 8` >- (qexists_tac `2` >> simp []) >>
     Cases_on `l < 16` >- (qexists_tac `3` >> simp []) >> Cases_on `l < 32` >- (qexists_tac `4` >> simp []) >>
     Cases_on `l < 64` >- (qexists_tac `5` >> simp []) >> Cases_on `l < 128` >- (qexists_tac `6` >> simp []) >>
     qexists_tac `7` >> simp []) >>
  imp_res_tac bitTheory.LOG2_UNIQUE >> pop_assum SUBST1_TAC >> asm_rewrite_tac [] >>
  `k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7` by decide_tac >> pop_assum SUBST_ALL_TAC >>
  full_simp_tac std_ss [] >> decide_tac
QED
Definition split_def:
  split d c =
    let l = lps_of c ((d.range DIV 64) MOD 4); m = d.range - l in
      if m <= d.offset then (1 - c.valMPS, l, d.offset - m, 8 - LOG2 l, after_lps c)
      else (c.valMPS, m, d.offset, (if m < 256 then 1 else 0), after_mps c)
End
Definition moved_def:
  moved bits x off p n = <| range := x * 2 ** n; offset := off * 2 ** n + bits_value bits p n; position := p + n |>
End
Theorem renorm_moved:
  !bits x off p n. 256 <= x * 2 ** n /\ x * 2 ** n < 512 ==>
    renorm bits <| range := x; offset := off; position := p |> = moved bits x off p n
Proof
  rpt strip_tac >> qspecl_then [`n`, `bits`, `<| range := x; offset := off; position := p |>`] mp_tac renorm_steps >>
  asm_simp_tac (srw_ss()) [moved_def]
QED
Theorem split_decides:
  !bits d c bin x off n c1.
    c.pStateIdx < 64 /\ 256 <= d.range /\ d.range < 512 /\ d.offset < d.range /\ split d c = (bin, x, off, n, c1) ==>
    n <= 7 /\ 256 <= x * 2 ** n /\ x * 2 ** n < 512 /\ off < x /\ decode_decision bits d c = (bin, moved bits x off d.position n, c1)
Proof
  rpt gen_tac >> strip_tac >> qspecl_then [`c`, `d.range`] mp_tac mps_left >> asm_rewrite_tac [LET_THM] >> BETA_TAC >>
  qpat_x_assum `split _ _ = _` mp_tac >> rewrite_tac [split_def, decode_decision_def, LET_THM, GSYM lps_of_def] >> BETA_TAC >>
  qabbrev_tac `l = lps_of c ((d.range DIV 64) MOD 4)` >> strip_tac >> strip_tac >>
  Cases_on `d.range - l <= d.offset` >> full_simp_tac bool_ss [PAIR_EQ] >> rpt BasicProvers.VAR_EQ_TAC
  >- (qspec_then `l` mp_tac lps_shift >> asm_rewrite_tac [] >> strip_tac >>
      `d.offset - (d.range - l) < l` by
        (qpat_x_assum `d.offset < d.range` mp_tac >> qpat_x_assum `_ <= d.offset` mp_tac >> qpat_x_assum `l + 128 <= _` mp_tac >>
         rpt (pop_assum kall_tac) >> decide_tac) >>
      `8 - LOG2 l <= 7` by (qpat_x_assum `1 <= LOG2 l` mp_tac >> rpt (pop_assum kall_tac) >> decide_tac) >>
      asm_simp_tac bool_ss [renorm_moved, after_lps_def]) >>
  `d.offset < d.range - l /\ 128 <= d.range - l` by decide_tac >>
  Cases_on `d.range - l < 256` >> asm_rewrite_tac [after_mps_def]
  >- (`256 <= (d.range - l) * 2 ** 1 /\ (d.range - l) * 2 ** 1 < 512` by (simp_tac std_ss [] >> decide_tac) >>
      asm_simp_tac bool_ss [renorm_moved] >> decide_tac) >>
  `256 <= (d.range - l) * 2 ** 0 /\ (d.range - l) * 2 ** 0 < 512` by (simp_tac std_ss [] >> decide_tac) >>
  asm_simp_tac bool_ss [renorm_moved] >> decide_tac
QED
val _ = export_theory();
