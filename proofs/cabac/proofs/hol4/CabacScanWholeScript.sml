open HolKernel Parse boolLib bossLib arithmeticTheory listTheory rich_listTheory wordsTheory wordsLib blastLib;
open combinTheory pairTheory alignmentTheory arm8Theory arm8_stepTheory YugoArm8Theory;
open CabacSpecTheory CabacStepTheory CabacRowsTheory CabacStreamTheory CabacScanSpecTheory CabacScanFrameTheory CabacScanLoopTheory;
open CabacScanDecodeTheory CabacScanRefillTheory CabacScanLoadTheory CabacScanGlueTheory CabacScanInvariantTheory CabacScanMeaningTheory CabacScanJoinTheory CabacWindowTheory;
val _ = new_theory "CabacScanWhole";
val _ = intLib.deprecate_int ();
val _ = hide "flags";
val folded = REWRITE_RULE [GSYM leads_def] o BETA_RULE;
val accept = rpt conj_tac >> TRY (first_assum ACCEPT_TAC);

Theorem next_contexts:
  !data s0 pc d0 contexts limit flags seen d sig last rest s.
    world s0 pc data (LENGTH contexts) d0 /\
    scanning data s0 pc d0 contexts limit flags seen d ((sig,last) :: rest) s ==>
    s.MEM (s.REG 2w + s.REG 15w) = context_byte sig /\ s.MEM (s.REG 14w + s.REG 15w) = context_byte last /\
    aligned 3 (s.REG 6w) /\ context_ok sig /\ context_ok last /\
    (!c. context_ok c ==> mem_dword s.MEM (s.REG 6w + w2w (context_byte c) << 3) = EL (w2n (context_byte c)) cabac_rows /\
       ~word_bit 7 (context_byte c)) /\
    !sig1 last1 more. rest = (sig1,last1) :: more ==>
      s.MEM (s.REG 2w + s.REG 15w + 1w) = context_byte sig1 /\
      s.MEM (s.REG 14w + s.REG 15w + 1w) = context_byte last1 /\ context_ok sig1 /\ context_ok last1
Proof
  rpt gen_tac >> rewrite_tac [scanning_def, EVERY_DEF] >> strip_tac >>
  RULE_ASSUM_TAC (BETA_RULE o REWRITE_RULE [UNCURRY_DEF]) >>
  qpat_x_assum `context_ok sig /\ _` strip_assume_tac >>
  `LENGTH seen = LENGTH flags /\ LENGTH contexts = LENGTH seen + SUC (LENGTH rest)` by
    (qpat_x_assum `scanned _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [scanned_def, LENGTH]) >> decide_tac) >>
  `s.REG 2w = s0.REG 2w /\ s.REG 6w = s0.REG 6w /\ s.REG 14w = s0.REG 14w /\ aligned 3 (s0.REG 6w)` by
    metis_tac [reading_fixed, world_def] >>
  `LENGTH (seen ++ (sig,last) :: rest) = LENGTH contexts` by asm_rewrite_tac [LENGTH_APPEND, LENGTH] >>
  `!j. j < LENGTH contexts ==>
     s.MEM (s0.REG 2w + n2w j) = context_byte (FST (EL j (seen ++ (sig,last) :: rest))) /\
     s.MEM (s0.REG 14w + n2w j) = context_byte (SND (EL j (seen ++ (sig,last) :: rest)))` by
    (qpat_x_assum `holds _ _ _` mp_tac >> rewrite_tac [holds_def] >>
     qpat_assum `LENGTH (_ ++ _) = _` (fn th => rewrite_tac [th]) >> strip_tac >> first_assum ACCEPT_TAC) >>
  `EL (LENGTH flags) (seen ++ (sig,last) :: rest) = (sig,last)` by
    (qpat_x_assum `LENGTH seen = LENGTH flags` (fn th => rewrite_tac [GSYM th]) >>
     simp_tac std_ss [EL_LENGTH_APPEND, NULL_DEF, HD]) >>
  `LENGTH flags < LENGTH contexts` by decide_tac >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (qpat_assum `s.REG 2w = _` (fn th => rewrite_tac [th]) >> qpat_assum `s.REG 15w = _` (fn th => rewrite_tac [th]) >>
      res_tac >> asm_rewrite_tac [])
  >- (qpat_assum `s.REG 14w = _` (fn th => rewrite_tac [th]) >> qpat_assum `s.REG 15w = _` (fn th => rewrite_tac [th]) >>
      rewrite_tac [GSYM WORD_ADD_ASSOC, word_add_n2w] >> res_tac >> asm_rewrite_tac [])
  >- metis_tac []
  >- (qpat_assum `s.REG 6w = _` (fn th => rewrite_tac [th]) >> gen_tac >> strip_tac >> match_mp_tac holds_table >>
      qexistsl_tac [`pc`, `data`, `LENGTH contexts`, `d0`, `seen ++ (sig,last) :: rest`] >> accept) >>
  rpt gen_tac >> strip_tac >> qpat_x_assum `rest = _` SUBST_ALL_TAC >>
  `EL (LENGTH flags + 1) (seen ++ (sig,last) :: (sig1,last1) :: more) = (sig1,last1)` by
    (qpat_x_assum `LENGTH seen = LENGTH flags` (fn th => rewrite_tac [GSYM th]) >>
     simp_tac arith_ss [EL_APPEND2] >> rewrite_tac [ONE, EL, TL, HD]) >>
  `LENGTH flags + 1 < LENGTH contexts` by (qpat_x_assum `LENGTH contexts = _` mp_tac >> rewrite_tac [LENGTH] >> decide_tac) >>
  qpat_x_assum `EVERY _ _` (strip_assume_tac o BETA_RULE o REWRITE_RULE [EVERY_DEF, UNCURRY_DEF]) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (qpat_assum `s.REG 2w = _` (fn th => rewrite_tac [th]) >> qpat_assum `s.REG 15w = _` (fn th => rewrite_tac [th]) >>
      rewrite_tac [GSYM WORD_ADD_ASSOC, word_add_n2w] >> res_tac >> asm_rewrite_tac [])
  >- (qpat_assum `s.REG 14w = _` (fn th => rewrite_tac [th]) >> qpat_assum `s.REG 15w = _` (fn th => rewrite_tac [th]) >>
      rewrite_tac [GSYM WORD_ADD_ASSOC, word_add_n2w] >> res_tac >> asm_rewrite_tac [])
QED
Theorem scanning_refilled:
  !data s0 pc d0 contexts l limit flags seen d first rest s t word regs.
    world s0 pc data (LENGTH contexts) d0 /\ scanning data s0 pc d0 contexts l flags seen d (first :: rest) s /\
    limit <= 55 /\ word = n2w limit /\ ready pc t /\ frame regs s t /\ (!q. MEM q regs ==> MEM q changed) /\
    ~MEM 8w regs /\ ~MEM 12w regs /\ ~MEM 15w regs /\ ~MEM 16w regs /\ t.MEM = s.MEM /\
    t.REG 9w = (if word <+ s.REG 10w then refill_word (s.REG 9w)
       (swap (mem_dword s.MEM (s.REG 4w + (s.REG 11w + s.REG 10w) >>> 3))) (s.REG 11w + s.REG 10w)
       else s.REG 9w) /\
    t.REG 10w = (if word <+ s.REG 10w then 0w else s.REG 10w) /\
    t.REG 11w = (if word <+ s.REG 10w then s.REG 11w + s.REG 10w else s.REG 11w) ==>
    scanning data s0 pc d0 contexts limit flags seen d (first :: rest) t
Proof
  rpt gen_tac >> rewrite_tac [scanning_def] >> strip_tac >>
  `t.REG 12w = s.REG 12w /\ t.REG 15w = s.REG 15w /\ t.REG 16w = s.REG 16w` by metis_tac [frame_reg] >>
  `LENGTH seen = LENGTH flags /\ LENGTH contexts = LENGTH seen + SUC (LENGTH rest)` by
    (qpat_x_assum `scanned _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [scanned_def, LENGTH]) >> decide_tac) >>
  `LENGTH (seen ++ first :: rest) = LENGTH contexts` by asm_rewrite_tac [LENGTH_APPEND, LENGTH] >>
  `d.position DIV 8 + 8 <= LENGTH data` by
    (`(d0.position + 14 * (LENGTH contexts - 1)) DIV 8 + 8 <= LENGTH data` by metis_tac [world_def] >>
     `d.position <= d0.position + 14 * (LENGTH contexts - 1)` by decide_tac >>
     `d.position DIV 8 <= (d0.position + 14 * (LENGTH contexts - 1)) DIV 8` by
       (irule DIV_LE_MONOTONE >> asm_rewrite_tac [] >> decide_tac) >> decide_tac) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY (asm_rewrite_tac [] >> NO_TAC) >>
  match_mp_tac refill_reading >>
  qexistsl_tac [`l`, `s`, `LENGTH contexts`, `d0`, `seen ++ first :: rest`, `word`, `regs`] >> accept
QED
Theorem positions_left:
  !data s0 pc d0 contexts limit flags seen d rest s.
    world s0 pc data (LENGTH contexts) d0 /\ scanning data s0 pc d0 contexts limit flags seen d rest s ==>
    s.REG 13w - s.REG 15w = n2w (LENGTH rest) /\ LENGTH rest < 2 ** 62
Proof
  rpt gen_tac >> rewrite_tac [scanning_def] >> strip_tac >>
  `LENGTH contexts = LENGTH rest + LENGTH flags` by
    (qpat_x_assum `scanned _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [scanned_def]) >> decide_tac) >>
  `s.REG 13w = n2w (LENGTH contexts) /\ LENGTH contexts < 2 ** 62` by metis_tac [reading_fixed, world_def] >>
  asm_rewrite_tac [GSYM word_add_n2w, WORD_ADD_SUB] >> decide_tac
QED
val refill_27 = SIMP_RULE bool_ss [] (folded refill_at_56);
val refill_41 = SIMP_RULE bool_ss [] (folded refill_at_460);
val outside = EVAL_TAC >> metis_tac [];
Theorem pair_case:
  !sig last sig1 last1 more data s0 pc d0 contexts flags seen d s post.
    world s0 pc data (LENGTH contexts) d0 /\ (!t. finished data s0 pc d0 contexts t ==> leads pc t post) /\ ready pc s /\
    scanning data s0 pc d0 contexts 55 flags seen d ((sig,last) :: (sig1,last1) :: more) s /\
    s.PC = pc + 0x2cw /\ 2w <=+ s.REG 13w - s.REG 15w /\
    (!t flags1 seen1 d1. scanning data s0 pc d0 contexts 55 flags1 seen1 d1 more t /\ t.PC = pc + 0x2cw ==>
       leads pc t post) ==> leads pc s post
Proof
  rpt strip_tac >>
  match_mp_tac (folded more_pairs) >> accept  >>
  qx_gen_tac `t1` >> strip_tac >>
  `scanning data s0 pc d0 contexts 55 flags seen d ((sig,last) :: (sig1,last1) :: more) t1` by
  (match_mp_tac scanning_kept >> qexistsl_tac [`s`, `[17w]`] >> accept >> EVAL_TAC) >>
  match_mp_tac refill_27 >> accept >> qx_gen_tac `t2` >> strip_tac >>
  `scanning data s0 pc d0 contexts 27 flags seen d ((sig,last) :: (sig1,last1) :: more) t2` by
  (match_mp_tac scanning_refilled >> qexistsl_tac [`55`, `t1`, `27w`, `[9w; 10w; 11w; 20w; 21w]`] >> accept >> outside) >>
  qspecl_then [`data`, `s0`, `pc`, `d0`, `contexts`, `27`, `flags`, `seen`, `d`, `sig`, `last`, `(sig1,last1) :: more`, `t2`]
  mp_tac next_contexts >> (impl_tac >- accept) >> rewrite_tac [CONS_11, PAIR_EQ] >> strip_tac >>
  first_x_assum (qspecl_then [`sig1`, `last1`, `more`] (strip_assume_tac o REWRITE_RULE [])) >>
  match_mp_tac (folded load_pair) >>
  qexistsl_tac [`context_byte sig`, `context_byte sig1`, `context_byte last`, `context_byte last1`] >> accept >>
  TRY (res_tac >> NO_TAC) >> qx_gen_tac `t3` >> strip_tac >>
  `scanning data s0 pc d0 contexts 27 flags seen d ((sig,last) :: (sig1,last1) :: more) t3` by
  (match_mp_tac scanning_kept >> qexistsl_tac [`t2`, `[1w; 5w; 7w; 19w; 20w; 21w; 22w; 23w]`] >> accept >> EVAL_TAC) >>
  match_mp_tac first_position >>
  qexistsl_tac [`data`, `s0`, `d0`, `contexts`, `27`, `flags`, `seen`, `d`, `sig`, `last`, `(sig1,last1) :: more`] >>
  accept >> TRY (res_tac >> asm_rewrite_tac [] >> NO_TAC) >> TRY decide_tac >>
  qx_genl_tac [`t4`, `flag`, `pair`, `d1`] >> strip_tac >>
  match_mp_tac second_position >>
  qexistsl_tac [`data`, `s0`, `d0`, `contexts`, `27 + 14`, `flags ++ [flag]`, `seen ++ [pair]`, `d1`, `sig1`, `last1`, `more`] >>
  accept >> TRY (res_tac >> asm_rewrite_tac [] >> NO_TAC) >> TRY decide_tac >>
  qx_genl_tac [`t5`, `flag1`, `pair1`, `d2`] >> strip_tac >>
  first_x_assum match_mp_tac >>
  qexistsl_tac [`flags ++ [flag] ++ [flag1]`, `seen ++ [pair] ++ [pair1]`, `d2`] >> accept >>
  qpat_x_assum `scanning _ _ _ _ _ (27 + 14 + 14) _ _ _ _ _` mp_tac >> simp_tac std_ss []
QED
Theorem tail_case:
  !sig last data s0 pc d0 contexts flags seen d t1 post.
    world s0 pc data (LENGTH contexts) d0 /\ (!t. finished data s0 pc d0 contexts t ==> leads pc t post) /\ ready pc t1 /\
    scanning data s0 pc d0 contexts 55 flags seen d [(sig,last)] t1 /\
    t1.PC = pc + 0x1c8w /\ t1.REG 17w <> 0w ==> leads pc t1 post
Proof
  rpt strip_tac >>
  match_mp_tac (folded one_left) >> accept  >>
  qx_gen_tac `t2` >> strip_tac >>
  `scanning data s0 pc d0 contexts 55 flags seen d [(sig,last)] t2` by
    (match_mp_tac scanning_kept >> qexistsl_tac [`t1`, `[]`] >> accept >> EVAL_TAC) >>
  match_mp_tac refill_41 >> accept >> qx_gen_tac `t3` >> strip_tac >>
  `scanning data s0 pc d0 contexts 41 flags seen d [(sig,last)] t3` by
    (match_mp_tac scanning_refilled >> qexistsl_tac [`55`, `t2`, `41w`, `[9w; 10w; 11w; 22w; 23w]`] >> accept >> outside) >>
  qspecl_then [`data`, `s0`, `pc`, `d0`, `contexts`, `41`, `flags`, `seen`, `d`, `sig`, `last`, `[]`, `t3`]
    mp_tac next_contexts >> (impl_tac >- accept) >> strip_tac >>
  match_mp_tac (folded load_single) >> qexistsl_tac [`context_byte sig`, `context_byte last`] >> accept >>
  TRY (res_tac >> NO_TAC) >> qx_gen_tac `t4` >> strip_tac >>
  `scanning data s0 pc d0 contexts 41 flags seen d [(sig,last)] t4` by
    (match_mp_tac scanning_kept >> qexistsl_tac [`t3`, `[1w; 5w; 22w; 23w]`] >> accept >> EVAL_TAC) >>
  match_mp_tac third_position >>
  qexistsl_tac [`data`, `s0`, `d0`, `contexts`, `41`, `flags`, `seen`, `d`, `sig`, `last`, `[]`] >>
  accept >> TRY (res_tac >> asm_rewrite_tac [] >> NO_TAC) >> decide_tac
QED
Theorem one_position:
  !l : (context # context) list. ~(2 <= LENGTH l) /\ l <> [] ==> ?a b. l = [(a,b)]
Proof
  Cases >> simp [] >> Cases_on `t` >> simp [] >> metis_tac [PAIR]
QED
Theorem scan_loop:
  !n rest data s0 pc d0 contexts flags seen d s post. n = LENGTH rest /\
    world s0 pc data (LENGTH contexts) d0 /\ scanning data s0 pc d0 contexts 55 flags seen d rest s /\
    s.PC = pc + 0x2cw /\ (!t. finished data s0 pc d0 contexts t ==> leads pc t post) ==> leads pc s post
Proof
  completeInduct_on `n` >> rpt strip_tac >>
  `ready pc s` by metis_tac [scanning_def, reading_def] >>
  `s.REG 13w - s.REG 15w = n2w (LENGTH rest) /\ LENGTH rest < 2 ** 62` by metis_tac [positions_left] >>
  `LENGTH rest < 18446744073709551616` by
    (qpat_x_assum `LENGTH rest < _` mp_tac >> simp_tac std_ss [] >> decide_tac) >>
  `(2w <=+ n2w (LENGTH rest) : word64 <=> 2 <= LENGTH rest) /\ (n2w (LENGTH rest) = 0w : word64 <=> rest = [])` by
    (conj_tac >- asm_simp_tac std_ss [WORD_LS, w2n_n2w, dimword_64] >>
     asm_simp_tac std_ss [n2w_11, dimword_64, LENGTH_NIL]) >>
  Cases_on `2 <= LENGTH rest`
  >- (`?sig last sig1 last1 more. rest = (sig,last) :: (sig1,last1) :: more` by
        (Cases_on `rest` >> full_simp_tac std_ss [LENGTH] >> Cases_on `t` >> full_simp_tac std_ss [LENGTH] >>
         Cases_on `h` >> Cases_on `h'` >> metis_tac []) >>
      match_mp_tac pair_case >>
      qexistsl_tac [`sig`, `last`, `sig1`, `last1`, `more`, `data`, `s0`, `d0`, `contexts`, `flags`, `seen`, `d`] >>
      qpat_x_assum `rest = _` SUBST_ALL_TAC >> accept >- asm_rewrite_tac [] >>
      rpt strip_tac >> first_x_assum (qspec_then `LENGTH more` mp_tac) >>
      (impl_tac >- (qpat_x_assum `n = _` (fn th => rewrite_tac [th, LENGTH]) >> decide_tac)) >>
      disch_then match_mp_tac >>
      qexistsl_tac [`more`, `data`, `s0`, `d0`, `contexts`, `flags1`, `seen1`, `d1`] >> accept >> rewrite_tac []) >>
  match_mp_tac (folded no_pairs) >> accept >- asm_rewrite_tac [] >>
  qx_gen_tac `t1` >> strip_tac >>
  `scanning data s0 pc d0 contexts 55 flags seen d rest t1` by
    (match_mp_tac scanning_kept >> qexistsl_tac [`s`, `[17w]`] >> accept >> EVAL_TAC) >>
  Cases_on `rest = []`
  >- (match_mp_tac (folded none_left) >> accept >- asm_rewrite_tac [LENGTH] >>
      qx_gen_tac `t2` >> strip_tac >> qpat_x_assum `!t. finished _ _ _ _ _ t ==> _` match_mp_tac >>
      match_mp_tac ends_implicit >> qexistsl_tac [`55`, `flags`, `seen`, `d`, `t1`, `[12w]`] >>
      qpat_x_assum `rest = []` SUBST_ALL_TAC >> accept >> outside) >>
  `t1.REG 17w <> 0w` by asm_rewrite_tac [] >>
  `?sig last. rest = [(sig,last)]` by (match_mp_tac one_position >> accept) >>
  match_mp_tac tail_case >>
  qexistsl_tac [`sig`, `last`, `data`, `s0`, `d0`, `contexts`, `flags`, `seen`, `d`] >>
  qpat_x_assum `rest = _` SUBST_ALL_TAC >> accept
QED
val _ = export_theory();
