(* Decoding does not depend on where the input starts: with the first bytes left out, everything is the same except
   the position. The player gives the scan loop only the rest of the input. *)
open HolKernel Parse boolLib bossLib arithmeticTheory listTheory rich_listTheory pairTheory wordsTheory;
open CabacSpecTheory CabacScanSpecTheory CabacStreamTheory;
val _ = new_theory "CabacRest";

Definition moved_def:
  moved k d = <| range := d.range; offset := d.offset; position := k + d.position |>
End
Theorem moved_fields:
  !k d. (moved k d).range = d.range /\ (moved k d).offset = d.offset /\ (moved k d).position = k + d.position
Proof
  simp [moved_def]
QED
Theorem moved_back:
  !k d. k <= d.position ==> moved k <| range := d.range; offset := d.offset; position := d.position - k |> = d
Proof
  rpt strip_tac >> simp [moved_def, DB.fetch "CabacSpec" "decoder_component_equality"]
QED
Theorem moved_make:
  !k r off p. <| range := r; offset := off; position := k + p |> = moved k <| range := r; offset := off; position := p |>
Proof
  simp [moved_def]
QED
Theorem renorm_moved:
  !k bits rest. (!q. rest q = bits (k + q)) ==> !d. renorm bits (moved k d) = moved k (renorm rest d)
Proof
  rpt gen_tac >> strip_tac >>
  `!d. <| range := 2 * d.range; offset := 2 * d.offset + bit_at bits (k + d.position); position := k + d.position + 1 |> =
       moved k <| range := 2 * d.range; offset := 2 * d.offset + bit_at rest d.position; position := d.position + 1 |>` by
    (gen_tac >> asm_rewrite_tac [bit_at_def, GSYM moved_make, ADD_ASSOC]) >>
  qpat_x_assum `!q. rest q = _` kall_tac >>
  gen_tac >> completeInduct_on `256 - d.range` >> rpt strip_tac >>
  once_rewrite_tac [renorm_def] >> rewrite_tac [moved_fields] >> Cases_on `0 < d.range /\ d.range < 256` >> asm_rewrite_tac [] >>
  first_x_assum (qspec_then `256 - 2 * d.range` mp_tac) >> (impl_tac >- decide_tac) >>
  disch_then match_mp_tac >> simp_tac (srw_ss()) []
QED
Theorem decision_moved:
  !k bits rest d c. (!q. rest q = bits (k + q)) ==>
    decode_decision bits (moved k d) c = (\(b, e, c1). (b, moved k e, c1)) (decode_decision rest d c)
Proof
  rpt strip_tac >> rewrite_tac [decode_decision_def, LET_THM, moved_fields] >> BETA_TAC >> COND_CASES_TAC >>
  simp_tac bool_ss [UNCURRY_DEF, PAIR_EQ] >> drule renorm_moved >>
  disch_then (fn th => rewrite_tac [moved_make, th])
QED
Theorem significance_moved:
  !contexts k bits rest d. (!q. rest q = bits (k + q)) ==>
    read_significance bits (moved k d) contexts = (\(f, e, c). (f, moved k e, c)) (read_significance rest d contexts)
Proof
  Induct
  >- (rpt strip_tac >> simp_tac bool_ss [read_significance_def, UNCURRY_DEF]) >>
  Cases >> rpt strip_tac >> drule_then assume_tac decision_moved >>
  `!d. read_significance bits (moved k d) contexts = (\(f, e, c). (f, moved k e, c)) (read_significance rest d contexts)` by
    (gen_tac >> first_x_assum match_mp_tac >> first_assum ACCEPT_TAC) >>
  rewrite_tac [read_significance_def] >> asm_rewrite_tac [] >>
  `(?b1 d1 c1. decode_decision rest d q = (b1, d1, c1)) /\
   (!e. ?b2 d2 c2. decode_decision rest e r = (b2, d2, c2)) /\
   (!e. ?f d3 l. read_significance rest e contexts = (f, d3, l))` by metis_tac [PAIR] >>
  qpat_x_assum `!e. ?b2 d2 c2. decode_decision _ _ _ = _` (qspec_then `d1` strip_assume_tac) >>
  qpat_assum `!e. ?f d3 l. read_significance _ _ _ = _` (qspec_then `d1` strip_assume_tac) >>
  qpat_x_assum `!e. ?f d3 l. read_significance _ _ _ = _` (qspec_then `d2` strip_assume_tac) >>
  Cases_on `b1 = 0` >> Cases_on `b2 = 1` >> asm_simp_tac bool_ss [LET_THM, UNCURRY_DEF]
QED
Theorem el_rest:
  !i (l:'a list) n. EL n (DROP i l) = EL (i + n) l
Proof
  Induct >> Cases_on `l` >> simp [DROP_def, ADD_CLAUSES, EL] >> rpt gen_tac >>
  rpt (pop_assum kall_tac) >> `!m. EL m ([]:'a list) = HD []` by (Induct >> asm_simp_tac std_ss [EL, TL_DEF]) >> asm_rewrite_tac []
QED
Theorem stream_rest:
  !data i q. stream (DROP i data) q = stream data (8 * i + q)
Proof
  rpt gen_tac >> `0 < 8n` by decide_tac >>
  `(8 * i + q) DIV 8 = i + q DIV 8 /\ (8 * i + q) MOD 8 = q MOD 8` by
    (once_rewrite_tac [MULT_COMM] >> asm_simp_tac bool_ss [ADD_DIV_ADD_DIV, MOD_TIMES]) >>
  asm_rewrite_tac [stream_def, el_rest]
QED
val _ = export_theory();
