open HolKernel Parse boolLib bossLib arithmeticTheory listTheory CabacSpecTheory;
val _ = new_theory "CabacScanSpec";

Definition read_significance_def:
  read_significance bits d [] = ([T], d, []) /\
  read_significance bits d ((sig, last) :: contexts) =
    let (significant, d1, sig1) = decode_decision bits d sig in
      if significant = 0 then
        let (flags, d2, rest) = read_significance bits d1 contexts in
          (F :: flags, d2, (sig1, last) :: rest)
      else
        let (ends, d2, last1) = decode_decision bits d1 last in
          if ends = 1 then ([T], d2, (sig1, last1) :: contexts)
          else
            let (flags, d3, rest) = read_significance bits d2 contexts in
              (T :: flags, d3, (sig1, last1) :: rest)
End
Theorem last_cons:
  !x l. 0 < LENGTH l /\ LAST l ==> LAST (x :: l)
Proof
  gen_tac >> Cases >> rewrite_tac [LENGTH, prim_recTheory.LESS_REFL, LAST_CONS_cond, NOT_CONS_NIL] >>
  strip_tac >> asm_rewrite_tac []
QED
Theorem read_significance_cases:
  !bits d sig last contexts significant d1 sig1 ends d2 last1.
    decode_decision bits d sig = (significant, d1, sig1) /\
    decode_decision bits d1 last = (ends, d2, last1) ==>
    read_significance bits d ((sig, last) :: contexts) =
      if significant = 0 then
        let (flags, d3, rest) = read_significance bits d1 contexts in (F :: flags, d3, (sig1, last) :: rest)
      else if ends = 1 then ([T], d2, (sig1, last1) :: contexts)
      else let (flags, d3, rest) = read_significance bits d2 contexts in
        (T :: flags, d3, (sig1, last1) :: rest)
Proof
  rpt strip_tac >> asm_rewrite_tac [read_significance_def] >>
  simp_tac bool_ss [LET_THM, pairTheory.UNCURRY_DEF] >> asm_rewrite_tac [] >>
  simp_tac bool_ss [LET_THM, pairTheory.UNCURRY_DEF]
QED
fun rest_tac d =
  qspec_then d (qx_choosel_then [`f`, `e`, `g`] assume_tac)
    (METIS_PROVE [pairTheory.PAIR] ``!d. ?f e g. read_significance bits d contexts = (f, e, g)``) >>
  asm_rewrite_tac [] >> simp_tac bool_ss [LET_THM, pairTheory.UNCURRY_DEF, pairTheory.PAIR_EQ] >>
  first_x_assum (drule_then strip_assume_tac) >> strip_tac >>
  rpt BasicProvers.VAR_EQ_TAC >>
  asm_rewrite_tac [LENGTH] >> rpt conj_tac >> TRY decide_tac >>
  match_mp_tac last_cons >> asm_rewrite_tac [];
Theorem read_significance_lengths:
  !contexts bits d flags d1 rest. read_significance bits d contexts = (flags, d1, rest) ==>
    LENGTH rest = LENGTH contexts /\ 0 < LENGTH flags /\ LENGTH flags <= LENGTH contexts + 1 /\
    LAST flags
Proof
  Induct
  >- (rewrite_tac [read_significance_def, pairTheory.PAIR_EQ] >> rpt gen_tac >> strip_tac >>
      rpt BasicProvers.VAR_EQ_TAC >>
      rewrite_tac [LENGTH, LAST_DEF] >> decide_tac) >>
  Cases >> rpt gen_tac >>
  qabbrev_tac `a = decode_decision bits d q` >> PairCases_on `a` >>
  qabbrev_tac `b = decode_decision bits a1 r` >> PairCases_on `b` >>
  ntac 2 (qpat_x_assum `Abbrev _` (assume_tac o GSYM o REWRITE_RULE [markerTheory.Abbrev_def])) >>
  imp_res_tac read_significance_cases >> pop_assum (fn th => rewrite_tac [th]) >>
  Cases_on `a0 = 0` >> asm_rewrite_tac []
  >- rest_tac `a1` >>
  Cases_on `b0 = 1` >> asm_rewrite_tac []
  >- (rewrite_tac [pairTheory.PAIR_EQ] >> strip_tac >>
      rpt BasicProvers.VAR_EQ_TAC >>
      rewrite_tac [LENGTH, LAST_DEF] >> decide_tac)
  >- rest_tac `b1`
QED
val _ = export_theory();
