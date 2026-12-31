open HolKernel Parse boolLib bossLib arithmeticTheory listTheory rich_listTheory wordsTheory wordsLib;
open combinTheory pairTheory arm8Theory arm8_stepTheory YugoArm8Theory;
open CabacSpecTheory CabacStepTheory CabacRowsTheory CabacStreamTheory CabacScanSpecTheory CabacScanFrameTheory CabacScanLoopTheory CabacScanInvariantTheory;
val _ = new_theory "CabacScanMeaning";
val _ = intLib.deprecate_int ();
val _ = hide "flags";

Definition half_def:
  half data s0 pc d0 contexts limit flags seen d d1 sig sig1 last rest mask (s:arm8_state) <=>
    scanned (stream data) d0 contexts flags seen d ((sig,last) :: rest) /\
    reading data s0 pc d1 limit s /\ s.REG 15w = n2w (LENGTH flags) /\
    s.REG 16w = 0x8000000000000000w >>> LENGTH flags /\ s.REG 12w = mask /\
    holds s0 s.MEM (seen ++ (sig1,last) :: rest) /\
    context_ok last /\ EVERY (\(a,b). context_ok a /\ context_ok b) rest /\
    d1.position <= d0.position + 14 * LENGTH flags + 7
End
Definition both_def:
  both data s0 pc d0 contexts limit flags seen d d2 sig sig1 last last1 rest mask (s:arm8_state) <=>
    scanned (stream data) d0 contexts flags seen d ((sig,last) :: rest) /\
    reading data s0 pc d2 limit s /\ s.REG 15w = n2w (LENGTH flags) /\
    s.REG 16w = 0x8000000000000000w >>> LENGTH flags /\ s.REG 12w = mask /\
    holds s0 s.MEM (seen ++ (sig1,last1) :: rest) /\
    EVERY (\(a,b). context_ok a /\ context_ok b) rest /\
    d2.position <= d0.position + 14 * LENGTH flags + 14
End
Theorem frame_reg:
  !regs s t q. frame regs s t /\ ~MEM q regs ==> t.REG q = s.REG q
Proof
  rewrite_tac [frame_def] >> metis_tac []
QED
val decoding = ``[1w; 8w; 9w; 10w; 20w; 21w; 22w; 23w] : word5 list``;
fun keeps regs q = `t.REG ^q = s.REG ^q` by
  (irule frame_reg >> qexists_tac `^regs` >> asm_rewrite_tac [] >> EVAL_TAC);
val parts = REWRITE_RULE [scanned_def];
Theorem decode_first:
  !data s0 pc d0 contexts limit flags seen d sig last rest s model bin d1 sig1.
    world s0 pc data (LENGTH contexts) d0 /\
    scanning data s0 pc d0 contexts limit flags seen d ((sig,last) :: rest) s /\ limit + 7 <= 55 /\
    model = EL (w2n (context_byte sig)) cabac_rows /\ decode_decision (stream data) d sig = (bin, d1, sig1) ==>
    ?r1 gap1 n picked.
      decode_word (s.REG 8w) (s.REG 9w) model = (r1, gap1, n, picked) /\ 0x8000000000000000w <=+ s.REG 8w /\
      (!x. ym_region pc 720 x ==> ~(s.REG 2w + s.REG 15w = x)) /\ (word_bit 16 picked <=> bin = 1) /\ bin < 2 /\
      !t. ready pc t /\ frame ^decoding s t /\ t.REG 8w = r1 /\ t.REG 9w = gap1 /\ t.REG 10w = s.REG 10w + n2w n /\
          t.MEM = (s.REG 2w + s.REG 15w =+ w2w picked) s.MEM ==>
          half data s0 pc d0 contexts (limit + 7) flags seen d d1 sig sig1 last rest (flag_mask flags) t
Proof
  rpt gen_tac >> rewrite_tac [scanning_def, EVERY_DEF] >> strip_tac >>
  RULE_ASSUM_TAC (BETA_RULE o REWRITE_RULE [UNCURRY_DEF]) >>
  qpat_x_assum `context_ok sig /\ _` strip_assume_tac >>
  qspecl_then [`data`, `s0`, `pc`, `d`, `limit`, `s`, `sig`, `model`, `bin`, `d1`, `sig1`] mp_tac one_decode >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  `LENGTH seen = LENGTH flags /\ LENGTH contexts = LENGTH seen + SUC (LENGTH rest)` by
    (qpat_x_assum `scanned _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [scanned_def, LENGTH]) >> decide_tac) >>
  `s.REG 2w = s0.REG 2w` by metis_tac [reading_fixed] >>
  `LENGTH contexts < 2 ** 62 /\ !x. ym_region (s0.REG 2w) (LENGTH contexts) x ==>
     ~ym_region (s0.REG 14w) (LENGTH contexts) x` by metis_tac [world_def] >>
  qexistsl_tac [`r1`, `gap1`, `n`, `picked`] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (gen_tac >> strip_tac >> strip_tac >>
      `in_contexts s0 (LENGTH contexts) x` by
        (pop_assum (fn th => rewrite_tac [GSYM th]) >> rewrite_tac [in_contexts_def] >> disj1_tac >> asm_rewrite_tac [] >> irule context_place >>
         qpat_x_assum `LENGTH contexts < _` mp_tac >> asm_rewrite_tac [] >> decide_tac) >>
      metis_tac [world_def]) >>
  rpt strip_tac >> rewrite_tac [half_def] >>
  EVERY (map (keeps decoding) [``12w:word5``, ``15w:word5``, ``16w:word5``]) >>
  `t.MEM = (s0.REG 2w + n2w (LENGTH seen) =+ context_byte sig1) s.MEM` by metis_tac [] >>
  qspecl_then [`s0`, `s.MEM`, `seen`, `sig`, `last`, `rest`, `sig1`, `LENGTH contexts`] mp_tac holds_store >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY (metis_tac []) >> decide_tac
QED
Theorem decode_second:
  !data s0 pc d0 contexts limit flags seen d d1 sig sig1 last rest mask s model ends d2 last1.
    world s0 pc data (LENGTH contexts) d0 /\
    half data s0 pc d0 contexts limit flags seen d d1 sig sig1 last rest mask s /\ limit + 7 <= 55 /\
    model = EL (w2n (context_byte last)) cabac_rows /\ decode_decision (stream data) d1 last = (ends, d2, last1) ==>
    ?r1 gap1 n picked.
      decode_word (s.REG 8w) (s.REG 9w) model = (r1, gap1, n, picked) /\ 0x8000000000000000w <=+ s.REG 8w /\
      (!x. ym_region pc 720 x ==> ~(s.REG 14w + s.REG 15w = x)) /\ (word_bit 16 picked <=> ends = 1) /\ ends < 2 /\
      !t. ready pc t /\ frame ^decoding s t /\ t.REG 8w = r1 /\ t.REG 9w = gap1 /\ t.REG 10w = s.REG 10w + n2w n /\
          t.MEM = (s.REG 14w + s.REG 15w =+ w2w picked) s.MEM ==>
          both data s0 pc d0 contexts (limit + 7) flags seen d d2 sig sig1 last last1 rest mask t
Proof
  rpt gen_tac >> rewrite_tac [half_def] >> strip_tac >>
  qspecl_then [`data`, `s0`, `pc`, `d1`, `limit`, `s`, `last`, `model`, `ends`, `d2`, `last1`] mp_tac one_decode >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  `LENGTH seen = LENGTH flags /\ LENGTH contexts = LENGTH seen + SUC (LENGTH rest)` by
    (qpat_x_assum `scanned _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [scanned_def, LENGTH]) >> decide_tac) >>
  `s.REG 14w + s.REG 15w = s0.REG 14w + n2w (LENGTH seen)` by metis_tac [reading_fixed] >>
  `LENGTH contexts < 2 ** 62 /\ !x. ym_region (s0.REG 2w) (LENGTH contexts) x ==>
     ~ym_region (s0.REG 14w) (LENGTH contexts) x` by metis_tac [world_def] >>
  qexistsl_tac [`r1`, `gap1`, `n`, `picked`] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (gen_tac >> strip_tac >> strip_tac >>
      `in_contexts s0 (LENGTH contexts) x` by
        (pop_assum (fn th => rewrite_tac [GSYM th]) >>
         qpat_assum `s.REG 14w + _ = _` (fn th => rewrite_tac [th]) >> rewrite_tac [in_contexts_def] >> disj2_tac >> irule context_place >>
         rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> decide_tac) >>
      metis_tac [world_def]) >>
  rpt strip_tac >> rewrite_tac [both_def] >>
  EVERY (map (keeps decoding) [``12w:word5``, ``15w:word5``, ``16w:word5``]) >>
  `t.MEM = (s0.REG 14w + n2w (LENGTH seen) =+ context_byte last1) s.MEM` by metis_tac [] >>
  qspecl_then [`s0`, `s.MEM`, `seen`, `sig1`, `last`, `rest`, `last1`, `LENGTH contexts`] mp_tac holds_store >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY (metis_tac []) >> decide_tac
QED

Theorem next_place:
  !flags x. n2w (LENGTH (flags ++ [x])) = n2w (LENGTH flags) + 1w : word64 /\
    (0x8000000000000000w : word64) >>> LENGTH (flags ++ [x]) = 0x8000000000000000w >>> LENGTH flags >>> 1
Proof
  rewrite_tac [LENGTH_APPEND, LENGTH, LSR_ADD, word_add_n2w, ONE]
QED
Theorem mask_more:
  !flags. flag_mask (flags ++ [T]) = (flag_mask flags || 0x8000000000000000w >>> LENGTH flags) /\
          flag_mask (flags ++ [F]) = flag_mask flags
Proof
  rewrite_tac [flag_mask_append, flag_mask_def, ZERO_SHIFT, WORD_OR_CLAUSES]
QED
Theorem goes_on_insignificant:
  !data s0 pc d0 contexts limit flags seen d d1 sig sig1 last rest s t regs.
    half data s0 pc d0 contexts limit flags seen d d1 sig sig1 last rest (flag_mask flags) s /\
    decode_decision (stream data) d sig = (0, d1, sig1) /\
    ready pc t /\ frame regs s t /\ (!q. MEM q regs ==> MEM q changed) /\
    ~MEM 8w regs /\ ~MEM 9w regs /\ ~MEM 10w regs /\ ~MEM 11w regs /\ ~MEM 12w regs /\ t.MEM = s.MEM /\
    t.REG 16w = s.REG 16w >>> 1 /\ t.REG 15w = s.REG 15w + 1w ==>
    scanning data s0 pc d0 contexts limit (flags ++ [F]) (seen ++ [(sig1,last)]) d1 rest t
Proof
  rpt gen_tac >> rewrite_tac [half_def] >> strip_tac >> rewrite_tac [scanning_def, next_place, mask_more] >>
  `t.REG 12w = s.REG 12w` by metis_tac [frame_reg] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- metis_tac [reading_kept]
  >- metis_tac [scanned_insignificant]
  >- asm_rewrite_tac []
  >- asm_rewrite_tac []
  >- asm_rewrite_tac []
  >- asm_rewrite_tac [GSYM APPEND_ASSOC, APPEND]
  >- (rewrite_tac [LENGTH_APPEND, LENGTH] >> decide_tac)
QED
Theorem goes_on_significant:
  !data s0 pc d0 contexts limit flags seen d d1 d2 sig sig1 last last1 rest s t regs bin ends.
    both data s0 pc d0 contexts limit flags seen d d2 sig sig1 last last1 rest (flag_mask (flags ++ [T])) s /\
    decode_decision (stream data) d sig = (bin, d1, sig1) /\ bin <> 0 /\
    decode_decision (stream data) d1 last = (ends, d2, last1) /\ ends <> 1 /\
    ready pc t /\ frame regs s t /\ (!q. MEM q regs ==> MEM q changed) /\
    ~MEM 8w regs /\ ~MEM 9w regs /\ ~MEM 10w regs /\ ~MEM 11w regs /\ ~MEM 12w regs /\ t.MEM = s.MEM /\
    t.REG 16w = s.REG 16w >>> 1 /\ t.REG 15w = s.REG 15w + 1w ==>
    scanning data s0 pc d0 contexts limit (flags ++ [T]) (seen ++ [(sig1,last1)]) d2 rest t
Proof
  rpt gen_tac >> rewrite_tac [both_def] >> strip_tac >> rewrite_tac [scanning_def, next_place] >>
  `t.REG 12w = s.REG 12w` by metis_tac [frame_reg] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- metis_tac [reading_kept]
  >- metis_tac [scanned_significant]
  >- asm_rewrite_tac []
  >- asm_rewrite_tac []
  >- asm_rewrite_tac []
  >- asm_rewrite_tac [GSYM APPEND_ASSOC, APPEND]
  >- (rewrite_tac [LENGTH_APPEND, LENGTH] >> decide_tac)
QED
Theorem ends_last:
  !data s0 pc d0 contexts limit flags seen d d1 d2 sig sig1 last last1 rest s t bin.
    both data s0 pc d0 contexts limit flags seen d d2 sig sig1 last last1 rest (flag_mask (flags ++ [T])) s /\
    decode_decision (stream data) d sig = (bin, d1, sig1) /\ bin <> 0 /\
    decode_decision (stream data) d1 last = (1, d2, last1) /\ limit <= 55 /\
    ready pc t /\ frame [] s t /\ t.MEM = s.MEM /\ t.PC = pc + 0x2b4w ==>
    finished data s0 pc d0 contexts t
Proof
  rpt gen_tac >> rewrite_tac [both_def] >> strip_tac >> rewrite_tac [finished_def] >>
  `t.REG 12w = s.REG 12w` by metis_tac [frame_reg, MEM] >>
  qexistsl_tac [`flags ++ [T]`, `d2`, `seen ++ (sig1,last1) :: rest`] >> rpt conj_tac
  >- metis_tac [scanned_last]
  >- (`reading data s0 pc d2 limit t` by metis_tac [reading_kept, MEM] >> metis_tac [reading_weaker])
  >- first_assum ACCEPT_TAC
  >- asm_rewrite_tac []
  >- asm_rewrite_tac []
QED
(* No flag ended the scan, so the final position is significant. *)
Theorem ends_implicit:
  !data s0 pc d0 contexts limit flags seen d s t regs.
    scanning data s0 pc d0 contexts limit flags seen d [] s /\ limit <= 55 /\
    ready pc t /\ frame regs s t /\ (!q. MEM q regs ==> MEM q changed) /\
    ~MEM 8w regs /\ ~MEM 9w regs /\ ~MEM 10w regs /\ ~MEM 11w regs /\ t.MEM = s.MEM /\
    t.REG 12w = s.REG 12w || s.REG 16w /\ t.PC = pc + 0x2b4w ==>
    finished data s0 pc d0 contexts t
Proof
  rpt gen_tac >> rewrite_tac [scanning_def, APPEND_NIL] >> strip_tac >> rewrite_tac [finished_def] >>
  qexistsl_tac [`flags ++ [T]`, `d`, `seen`] >> rpt conj_tac
  >- metis_tac [scanned_all]
  >- (`reading data s0 pc d limit t` by metis_tac [reading_kept, MEM] >> metis_tac [reading_weaker])
  >- first_assum ACCEPT_TAC
  >- asm_rewrite_tac []
  >- asm_rewrite_tac [mask_more]
QED
val _ = export_theory();
