open HolKernel Parse boolLib bossLib arithmeticTheory listTheory rich_listTheory wordsTheory wordsLib blastLib;
open combinTheory pairTheory alignmentTheory arm8Theory arm8_stepTheory YugoArm8Theory MachineTheory CabacMemoryTheory;
open CabacSpecTheory CabacStepTheory CabacRowsTheory CabacStreamTheory CabacCorrectTheory CabacScanSpecTheory CabacScanFrameTheory CabacScanLoopTheory;
open CabacScanInvariantTheory CabacScanJoinTheory CabacScanWholeTheory CabacScanEdgeTheory CabacScanMemoryTheory;
val _ = new_theory "CabacScanCorrect";
val _ = intLib.deprecate_int ();
val _ = hide "flags";
val folded = REWRITE_RULE [GSYM leads_def] o BETA_RULE;

Definition word_at_def:
  word_at (t:arm8_state) base i = mem_dword t.MEM (base + n2w (8 * i))
End
(* The contexts of the last flags start this far after those of the significant flags. The distance is any
   64-bit number, so they may lie anywhere, before or after. *)
Definition lasts_def:
  lasts s = s.REG 2w + word_at s (s.REG 0w) 2
End
Definition scan_placed_def:
  scan_placed s contexts (data:word8 list) <=>
    ym_environment s /\ ~s.SCTLR_EL1.A /\ EVERY (ym_word s.MEM s.PC) y_scan_2escan_arm8_code /\
    w2n s.PC + 720 <= 2 ** 64 /\ aligned 4 s.SP_EL0 /\ 48 <= w2n s.SP_EL0 /\
    w2n (s.REG 0w) + 40 <= 2 ** 64 /\ w2n (s.REG 0w) MOD 8 = 0 /\
    LENGTH contexts < 2 ** 62 /\ s.REG 3w = word_at s (s.REG 0w) 2 + n2w (LENGTH contexts) /\
    w2n (s.REG 2w) + LENGTH contexts <= 2 ** 64 /\
    ym_view s.MEM (s.REG 2w) (MAP (\c. context_byte (FST c)) contexts) /\
    w2n (lasts s) + LENGTH contexts <= 2 ** 64 /\
    ym_view s.MEM (lasts s) (MAP (\c. context_byte (SND c)) contexts) /\
    LENGTH data < 2 ** 60 /\ w2n (s.REG 4w) + LENGTH data <= 2 ** 64 /\ ym_view s.MEM (s.REG 4w) data /\
    w2n (s.REG 6w) + 1024 <= 2 ** 64 /\ w2n (s.REG 6w) MOD 8 = 0 /\ ym_view s.MEM (s.REG 6w) cabac_rows /\
    ym_separate (s.SP_EL0 - 48w) 48 s.PC 720 /\ ym_separate (s.REG 0w) 40 s.PC 720 /\
    ym_separate (s.REG 0w) 40 (s.SP_EL0 - 48w) 48 /\
    ym_separate (s.REG 4w) (LENGTH data) (s.SP_EL0 - 48w) 48 /\
    ym_separate (s.REG 6w) 1024 (s.SP_EL0 - 48w) 48 /\
    ym_separate (s.REG 2w) (LENGTH contexts) (lasts s) (LENGTH contexts) /\
    ym_separate (s.REG 2w) (LENGTH contexts) s.PC 720 /\
    ym_separate (s.REG 2w) (LENGTH contexts) (s.SP_EL0 - 48w) 48 /\
    ym_separate (s.REG 2w) (LENGTH contexts) (s.REG 0w) 40 /\
    ym_separate (s.REG 4w) (LENGTH data) (s.REG 2w) (LENGTH contexts) /\
    ym_separate (s.REG 6w) 1024 (s.REG 2w) (LENGTH contexts) /\
    ym_separate (lasts s) (LENGTH contexts) s.PC 720 /\
    ym_separate (lasts s) (LENGTH contexts) (s.SP_EL0 - 48w) 48 /\
    ym_separate (lasts s) (LENGTH contexts) (s.REG 0w) 40 /\
    ym_separate (s.REG 4w) (LENGTH data) (lasts s) (LENGTH contexts) /\
    ym_separate (s.REG 6w) 1024 (lasts s) (LENGTH contexts)
End

Theorem pushed_words:
  !s. pushed s = put_words s.MEM (s.SP_EL0 - 48w) [s.REG 24w; s.REG 23w; s.REG 22w; s.REG 21w; s.REG 20w; s.REG 19w]
Proof
  gen_tac >> rewrite_tac [pushed_def, put_words_def] >> simp []
QED
Theorem rows_length:
  LENGTH cabac_rows = 128
Proof
  rewrite_tac [cabac_rows_def] >> EVAL_TAC
QED
Theorem below_stack:
  !(a:word64). 48 <= w2n a ==> w2n (a - 48w) + 48 <= 2 ** 64
Proof
  rpt strip_tac >>
  `48w <=+ a` by (rewrite_tac [WORD_LS] >> pop_assum mp_tac >> simp_tac std_ss [w2n_n2w, dimword_64]) >>
  `w2n (a - 48w) = w2n a - 48` by
    (drule word_sub_w2n >> disch_then SUBST1_TAC >> simp_tac std_ss [w2n_n2w, dimword_64]) >>
  assume_tac (REWRITE_RULE [dimword_64] (Q.SPEC `a` (INST_TYPE [``:'a`` |-> ``:64``] w2n_lt))) >>
  full_simp_tac std_ss [] >> decide_tac
QED
val placed_contexts = rewrite_tac [in_contexts_def] >>
  EVERY (map (fn q => qpat_assum q (fn th => rewrite_tac [th]))
    [`t.REG 2w = _`, `t.REG 4w = _`, `t.REG 6w = _`, `t.REG 14w = _`]);
Theorem scan_starts:
  !s contexts data d0 t.
    scan_placed s contexts data /\ EVERY (\(a,b). context_ok a /\ context_ok b) contexts /\
    reads (stream data) d0 (word_at s (s.REG 0w) 0) (word_at s (s.REG 0w) 1) 0 /\
    d0.position = w2n (word_at s (s.REG 0w) 3) /\
    (d0.position + 14 * (LENGTH contexts - 1)) DIV 8 + 8 <= LENGTH data /\
    ready s.PC t /\ t.MEM = pushed s /\
    (!q. ~MEM q [8w; 9w; 10w; 11w; 12w; 13w; 14w; 15w; 16w] ==> t.REG q = s.REG q) /\
    t.REG 8w = mem_dword (pushed s) (s.REG 0w) /\ t.REG 9w = mem_dword (pushed s) (s.REG 0w + 8w) /\
    t.REG 11w = mem_dword (pushed s) (s.REG 0w + 24w) /\ t.REG 10w = 0w /\ t.REG 12w = 0w /\ t.REG 15w = 0w /\
    t.REG 13w = s.REG 3w - mem_dword (pushed s) (s.REG 0w + 16w) /\
    t.REG 14w = s.REG 2w + mem_dword (pushed s) (s.REG 0w + 16w) /\ t.REG 16w = 0x8000000000000000w ==>
    t.REG 14w = lasts s /\ world t s.PC data (LENGTH contexts) d0 /\
    scanning data t s.PC d0 contexts 55 [] [] d0 contexts t
Proof
  rewrite_tac [scan_placed_def] >> rpt gen_tac >> strip_tac >>
  `t.REG 0w = s.REG 0w /\ t.REG 2w = s.REG 2w /\ t.REG 4w = s.REG 4w /\ t.REG 6w = s.REG 6w` by
    (rpt conj_tac >> first_x_assum irule >> EVAL_TAC) >>
  `w2n (s.SP_EL0 - 48w) + 48 <= 2 ** 64` by
    (match_mp_tac below_stack >> first_assum ACCEPT_TAC) >>
  `!x. ~ym_region (s.SP_EL0 - 48w) 48 x ==> pushed s x = s.MEM x` by
    (rpt strip_tac >> rewrite_tac [pushed_words] >> irule put_words_other >> asm_simp_tac std_ss [LENGTH]) >>
  `(!x. ym_region (s.REG 0w) 40 x ==> ~ym_region (s.SP_EL0 - 48w) 48 x) /\
   (!x. ym_region (s.REG 2w) (LENGTH contexts) x ==> ~ym_region (lasts s) (LENGTH contexts) x) /\
   (!x. ym_region (lasts s) (LENGTH contexts) x ==> ~ym_region (s.SP_EL0 - 48w) 48 x) /\
   (!x. ym_region (lasts s) (LENGTH contexts) x ==> ~ym_region s.PC 720 x) /\
   (!x. ym_region (s.REG 4w) (LENGTH data) x ==> ~ym_region (lasts s) (LENGTH contexts) x) /\
   (!x. ym_region (s.REG 6w) 1024 x ==> ~ym_region (lasts s) (LENGTH contexts) x) /\
   (!x. ym_region (s.REG 2w) (LENGTH contexts) x ==> ~ym_region (s.SP_EL0 - 48w) 48 x) /\
   (!x. ym_region (s.REG 4w) (LENGTH data) x ==> ~ym_region (s.SP_EL0 - 48w) 48 x) /\
   (!x. ym_region (s.REG 6w) 1024 x ==> ~ym_region (s.SP_EL0 - 48w) 48 x) /\
   (!x. ym_region (s.REG 2w) (LENGTH contexts) x ==> ~ym_region s.PC 720 x) /\
   (!x. ym_region (s.REG 4w) (LENGTH data) x ==> ~ym_region (s.REG 2w) (LENGTH contexts) x) /\
   (!x. ym_region (s.REG 6w) 1024 x ==> ~ym_region (s.REG 2w) (LENGTH contexts) x)` by
    (rpt conj_tac >> match_mp_tac apart >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `!i. i < 5 ==> mem_dword (pushed s) (s.REG 0w + n2w (8 * i)) = word_at s (s.REG 0w) i` by
    (rpt strip_tac >> rewrite_tac [word_at_def] >> irule mem_dword_other >> rpt strip_tac >> first_x_assum irule >>
     qpat_x_assum `!x. ym_region (s.REG 0w) 40 x ==> _` match_mp_tac >> match_mp_tac region_inside >>
     qexistsl_tac [`8 * i`, `8`] >> asm_rewrite_tac [] >> simp_tac std_ss [] >> decide_tac) >>
  `t.REG 8w = word_at s (s.REG 0w) 0 /\ t.REG 9w = word_at s (s.REG 0w) 1 /\ t.REG 11w = word_at s (s.REG 0w) 3` by
    (first_assum (qspec_then `0` mp_tac) >> first_assum (qspec_then `1` mp_tac) >> first_x_assum (qspec_then `3` mp_tac) >>
     simp_tac std_ss [WORD_ADD_0] >> rpt strip_tac >> asm_rewrite_tac []) >>
  `t.REG 13w = n2w (LENGTH contexts) /\ t.REG 14w = lasts s` by
    (`mem_dword (pushed s) (s.REG 0w + 16w) = word_at s (s.REG 0w) 2` by
       (first_x_assum (qspec_then `2` mp_tac) >> simp_tac std_ss []) >>
     asm_rewrite_tac [lasts_def, WORD_ADD_SUB2]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- (rewrite_tac [world_def] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
      >- (asm_rewrite_tac [] >> irule aligned_dword >> first_assum ACCEPT_TAC)
      >- (rpt strip_tac >> qpat_assum `t.REG 6w = _` (fn th => rewrite_tac [th]) >>
          qpat_assum `t.MEM = _` (fn th => rewrite_tac [th]) >>
          `mem_dword (pushed s) (s.REG 6w + n2w k << 3) = mem_dword s.MEM (s.REG 6w + n2w k << 3)` by
            (irule mem_dword_other >> rpt strip_tac >> first_x_assum irule >>
             qpat_x_assum `!x. ym_region (s.REG 6w) 1024 x ==> ~ym_region (_ - _) _ x` match_mp_tac >>
             match_mp_tac region_inside >> qexistsl_tac [`8 * k`, `8`] >>
             `n2w k << 3 = n2w (8 * k) : word64` by simp_tac std_ss [WORD_MUL_LSL, word_mul_n2w] >>
             pop_assum (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th])) >> asm_rewrite_tac [] >>
             simp_tac std_ss [] >> decide_tac) >>
          pop_assum SUBST1_TAC >> irule view_dwords >> asm_rewrite_tac [rows_length])
      >- (qpat_assum `t.REG 4w = _` (fn th => rewrite_tac [th]) >> qpat_assum `t.MEM = _` (fn th => rewrite_tac [th]) >>
          qpat_x_assum `ym_view s.MEM (s.REG 4w) data` mp_tac >> rewrite_tac [view_bytes] >> rpt strip_tac >>
          `ym_region (s.REG 4w) (LENGTH data) (s.REG 4w + n2w i)` by
            (irule byte_in_span >> full_simp_tac std_ss [] >> decide_tac) >>
          metis_tac [])
      >- asm_rewrite_tac []
      >- (placed_contexts >> metis_tac [])
      >- (placed_contexts >> metis_tac [])
      >- (placed_contexts >> rpt gen_tac >> strip_tac >> strip_tac >>
          `ym_region (s.REG 6w) 1024 x` by
            (match_mp_tac region_inside >> qexistsl_tac [`8 * k`, `8`] >>
             `n2w k << 3 = n2w (8 * k) : word64` by simp_tac std_ss [WORD_MUL_LSL, word_mul_n2w] >>
             pop_assum (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th])) >> rpt conj_tac >>
             TRY (first_assum ACCEPT_TAC) >> simp_tac std_ss [] >> decide_tac) >>
          metis_tac [])) >>
  `w2n (t.REG 11w) + 55 <= 8 * LENGTH data` by
    (`w2n (t.REG 11w) = d0.position` by asm_rewrite_tac [] >> pop_assum SUBST1_TAC >>
     qabbrev_tac `far = d0.position + 14 * (LENGTH contexts - 1)` >>
     `d0.position <= far` by (qunabbrev_tac `far` >> rewrite_tac [LESS_EQ_ADD]) >>
     assume_tac (Q.SPEC `far` (MATCH_MP DIVISION (DECIDE ``0 < 8n``))) >>
     qpat_x_assum `_ + 8 <= LENGTH data` mp_tac >> pop_assum mp_tac >> pop_assum mp_tac >> rpt (pop_assum kall_tac) >> decide_tac) >>
  rewrite_tac [scanning_def, reading_def, scanned_start, LENGTH, flag_mask_def, SHIFT_ZERO, APPEND, MULT_CLAUSES, ADD_CLAUSES] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  FIRST (map (fn t => t >> NO_TAC)
    [rewrite_tac [frame_def],
     asm_rewrite_tac [word_0_n2w, ADD_CLAUSES, LESS_EQ_REFL, ZERO_LESS_EQ],
     asm_rewrite_tac [word_0_n2w] >> first_assum ACCEPT_TAC,
     decide_tac,
     rewrite_tac [holds_def] >>
      qpat_assum `t.REG 2w = _` (fn th => rewrite_tac [th]) >> qpat_assum `t.REG 14w = lasts s` (fn th => rewrite_tac [th]) >>
      qpat_assum `t.MEM = _` (fn th => rewrite_tac [th]) >> ntac 2 strip_tac >>
      imp_res_tac group_view >> metis_tac [context_place]])
QED
Definition scan_decoded_def:
  scan_decoded s data d0 contexts (t:arm8_state) <=>
    t.PC = s.REG 30w /\ ym_preserved s t /\
    (?flags d contexts1. read_significance (stream data) d0 contexts = (flags, d, contexts1) /\
       reads (stream data) d (word_at t (s.REG 0w) 0) (word_at t (s.REG 0w) 1) (w2n (word_at t (s.REG 0w) 2)) /\
       w2n (word_at t (s.REG 0w) 2) <= 55 /\
       d.position = w2n (word_at t (s.REG 0w) 3) + w2n (word_at t (s.REG 0w) 2) /\
       w2n (word_at t (s.REG 0w) 3) + 55 <= 8 * LENGTH data /\
       word_at t (s.REG 0w) 4 = flag_mask flags /\
       ym_view t.MEM (s.REG 2w) (MAP (\c. context_byte (FST c)) contexts1) /\
       ym_view t.MEM (lasts s) (MAP (\c. context_byte (SND c)) contexts1)) /\
    !a. ~ym_region (s.REG 0w) 40 a /\ ~ym_region (s.REG 2w) (LENGTH contexts) a /\
        ~ym_region (lasts s) (LENGTH contexts) a /\
        ~ym_region (s.SP_EL0 - 48w) 48 a ==> t.MEM a = s.MEM a
End
Theorem stack_aligned:
  !a:word64. aligned 4 a ==> aligned 3 (a - 48w) /\ aligned 3 (a - 48w + 16w) /\ aligned 3 (a - 48w + 32w)
Proof
  rewrite_tac [aligned_extract] >> BBLAST_TAC
QED
Theorem words_aligned:
  !a:word64. aligned 3 a ==> aligned 3 (a + 16w) /\ aligned 3 (a + 24w) /\ aligned 3 (a + 32w)
Proof
  rewrite_tac [aligned_extract] >> BBLAST_TAC
QED
fun nth_word th i = CONV_RULE (RAND_CONV EVAL) (SIMP_RULE std_ss [WORD_ADD_0] (SPEC i th));
Theorem scan_finishes:
  !s contexts data d0 t u.
    scan_placed s contexts data /\ ready s.PC t /\ t.MEM = pushed s /\ t.SP_EL0 = s.SP_EL0 - 48w /\
    (!q. ~MEM q [8w; 9w; 10w; 11w; 12w; 13w; 14w; 15w; 16w] ==> t.REG q = s.REG q) /\
    t.REG 14w = lasts s /\ finished data t s.PC d0 contexts u ==>
    leads s.PC u (scan_decoded s data d0 contexts)
Proof
  rewrite_tac [scan_placed_def, finished_def, reading_def, frame_def, holds_def, in_contexts_def, DE_MORGAN_THM] >> rpt gen_tac >> strip_tac >>
  `LENGTH contexts1 = LENGTH contexts` by metis_tac [read_significance_lengths] >>
  `s.PSTATE.EL = 0w /\ u.PSTATE.EL = 0w` by full_simp_tac std_ss [ym_environment_def, ready_def] >>
  `t.REG 0w = s.REG 0w /\ t.REG 2w = s.REG 2w` by (conj_tac >> first_x_assum irule >> EVAL_TAC) >>
  `!q. MEM q [0w; 2w; 25w; 26w; 27w; 28w; 29w; 30w] ==> u.REG q = s.REG q` by
    (rpt strip_tac >>
     `~MEM q changed /\ ~MEM q [8w; 9w; 10w; 11w; 12w; 13w; 14w; 15w; 16w]` by
       (pop_assum mp_tac >> rewrite_tac [MEM] >> strip_tac >> pop_assum SUBST1_TAC >> EVAL_TAC) >>
     metis_tac []) >>
  `u.REG 0w = s.REG 0w` by (first_x_assum match_mp_tac >> rewrite_tac [MEM]) >>
  `w2n (s.SP_EL0 - 48w) + 48 <= 2 ** 64` by (match_mp_tac below_stack >> first_assum ACCEPT_TAC) >>
  `(!x. ym_region (s.SP_EL0 - 48w) 48 x ==> ~ym_region (s.REG 0w) 40 x) /\
   (!x. ym_region (s.REG 0w) 40 x ==> ~ym_region s.PC 720 x) /\
   (!x. ym_region (s.REG 2w) (LENGTH contexts) x ==> ~ym_region (s.REG 0w) 40 x) /\
   (!x. ym_region (lasts s) (LENGTH contexts) x ==> ~ym_region (s.REG 0w) 40 x) /\
   (!x. ym_region (lasts s) (LENGTH contexts) x ==> ~ym_region (s.SP_EL0 - 48w) 48 x) /\
   (!x. ym_region (s.REG 2w) (LENGTH contexts) x ==> ~ym_region (s.SP_EL0 - 48w) 48 x)` by
    (`!x. ym_region (s.REG 0w) 40 x ==> ~ym_region (s.SP_EL0 - 48w) 48 x` by
       (match_mp_tac apart >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
     conj_tac >- metis_tac [] >>
     rpt conj_tac >> match_mp_tac apart >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qabbrev_tac `m = put_words u.MEM (s.REG 0w) [u.REG 8w; u.REG 9w; u.REG 10w; u.REG 11w; u.REG 12w]` >>
  `!i. i < 5 ==> mem_dword m (s.REG 0w + n2w (8 * i)) = EL i [u.REG 8w; u.REG 9w; u.REG 10w; u.REG 11w; u.REG 12w]` by
    (rpt strip_tac >> qunabbrev_tac `m` >> match_mp_tac put_words_get >> asm_simp_tac std_ss [LENGTH]) >>
  `!x. ~ym_region (s.REG 0w) 40 x ==> m x = u.MEM x` by
    (rpt strip_tac >> qunabbrev_tac `m` >> match_mp_tac put_words_other >> asm_simp_tac std_ss [LENGTH]) >>
  `!i. i < 6 ==> mem_dword m (s.SP_EL0 - 48w + n2w (8 * i)) =
     EL i [s.REG 24w; s.REG 23w; s.REG 22w; s.REG 21w; s.REG 20w; s.REG 19w]` by
    (rpt strip_tac >>
     `mem_dword m (s.SP_EL0 - 48w + n2w (8 * i)) = mem_dword (pushed s) (s.SP_EL0 - 48w + n2w (8 * i))` by
       (irule mem_dword_other >> rpt strip_tac >>
        `ym_region (s.SP_EL0 - 48w) 48 x` by
          (match_mp_tac region_inside >> qexistsl_tac [`8 * i`, `8`] >> asm_rewrite_tac [] >>
           simp_tac std_ss [] >> decide_tac) >>
        metis_tac []) >>
     pop_assum SUBST1_TAC >> rewrite_tac [pushed_words] >> match_mp_tac put_words_get >> asm_simp_tac std_ss [LENGTH]) >>
  imp_res_tac stack_aligned >>
  `aligned 3 (s.REG 0w)` by (match_mp_tac aligned_dword >> first_assum ACCEPT_TAC) >>
  imp_res_tac words_aligned >>
  match_mp_tac (folded epilogue) >> qexists_tac `m` >>
  `u.SP_EL0 = s.SP_EL0 - 48w` by asm_rewrite_tac [] >>
  asm_rewrite_tac [] >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `!k. k + 8 <= 40 ==> ~ym_region (s.REG 0w + n2w k) 8 x` by
        (rpt strip_tac >> `ym_region (s.REG 0w) 40 x` by
           (match_mp_tac region_inside >> qexistsl_tac [`k`, `8`] >> asm_rewrite_tac [] >> simp_tac std_ss []) >>
         metis_tac []) >>
      first_assum (qspec_then `0` mp_tac) >> first_assum (qspec_then `8` mp_tac) >> first_assum (qspec_then `16` mp_tac) >>
      first_assum (qspec_then `24` mp_tac) >> first_x_assum (qspec_then `32` mp_tac) >>
      simp_tac std_ss [WORD_ADD_0])
  >- (qunabbrev_tac `m` >> rewrite_tac [put_words_def, GSYM WORD_ADD_ASSOC, word_add_n2w] >> simp_tac std_ss [] >> asm_rewrite_tac []) >>
  qx_gen_tac `v` >> strip_tac >> rewrite_tac [scan_decoded_def] >>
  `!q. MEM q [25w; 26w; 27w; 28w; 29w; 30w] ==> v.REG q = s.REG q` by
    (rpt strip_tac >> `u.REG q = s.REG q` by (first_x_assum match_mp_tac >> full_simp_tac std_ss [MEM]) >>
     pop_assum (fn th => rewrite_tac [GSYM th]) >> first_x_assum match_mp_tac >>
     full_simp_tac std_ss [MEM] >> EVAL_TAC) >>
  rpt conj_tac
  >- (asm_rewrite_tac [] >> first_x_assum match_mp_tac >> rewrite_tac [MEM])
  >- (qpat_x_assum `!i. i < 6 ==> _` (fn th => map_every (fn i => assume_tac (nth_word th i)) [``0:num``, ``1:num``, ``2:num``, ``3:num``, ``4:num``, ``5:num``]) >>
      `v.REG 25w = s.REG 25w /\ v.REG 26w = s.REG 26w /\ v.REG 27w = s.REG 27w /\ v.REG 28w = s.REG 28w /\
       v.REG 29w = s.REG 29w` by (rpt conj_tac >> first_x_assum match_mp_tac >> rewrite_tac [MEM]) >>
      rewrite_tac [ym_preserved_def] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
      >- (rpt (qpat_x_assum `_.PSTATE.EL = _` SUBST1_TAC) >> rewrite_tac [])
      >- (qpat_x_assum `v.SP_EL0 = _` SUBST1_TAC >> rewrite_tac [WORD_SUB_ADD]) >>
      first_assum (fn th => (if is_eq (concl th) then SUBST1_TAC th else NO_TAC) >> first_assum ACCEPT_TAC))
  >- (qexistsl_tac [`flags`, `d`, `contexts1`] >>
      `!i. i < 5 ==> word_at v (s.REG 0w) i = EL i [u.REG 8w; u.REG 9w; u.REG 10w; u.REG 11w; u.REG 12w]` by
        (rpt strip_tac >> asm_simp_tac bool_ss [word_at_def]) >>
      pop_assum (fn th => map_every (fn i => assume_tac (nth_word th i))
        [``0:num``, ``1:num``, ``2:num``, ``3:num``, ``4:num``]) >>
      asm_rewrite_tac [group_view] >> rpt strip_tac >>
      `ym_region (s.REG 2w) (LENGTH contexts) (s.REG 2w + n2w j) /\
       ym_region (lasts s) (LENGTH contexts) (lasts s + n2w j)` by
        (conj_tac >> match_mp_tac context_place >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
      metis_tac []) >>
  rpt strip_tac >> asm_rewrite_tac [] >>
  `pushed s a = s.MEM a` by
    (rewrite_tac [pushed_words] >> match_mp_tac put_words_other >> asm_simp_tac std_ss [LENGTH]) >>
  metis_tac []
QED
Theorem scan_decodes:
  !s contexts data d.
    scan_placed s contexts data /\ EVERY (\(a,b). context_ok a /\ context_ok b) contexts /\
    reads (stream data) d (word_at s (s.REG 0w) 0) (word_at s (s.REG 0w) 1) 0 /\
    d.position = w2n (word_at s (s.REG 0w) 3) /\
    (d.position + 14 * (LENGTH contexts - 1)) DIV 8 + 8 <= LENGTH data ==>
    ?k t. ym_steps y_scan_2escan_arm8_code y_scan_2escan_arm8_returns s.PC k s t /\
          scan_decoded s data d contexts t
Proof
  rpt strip_tac >> rewrite_tac [GSYM leads_def] >>
  qpat_assum `scan_placed _ _ _` (strip_assume_tac o REWRITE_RULE [scan_placed_def]) >>
  `w2n (s.SP_EL0 - 48w) + 48 <= 2 ** 64` by (match_mp_tac below_stack >> first_assum ACCEPT_TAC) >>
  `!x. ym_region (s.SP_EL0 - 48w) 48 x ==> ~ym_region s.PC 720 x` by
    (match_mp_tac apart >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `!a:word64. a + 0xFFFFFFFFFFFFFFD0w = a - 48w /\ a + 0xFFFFFFFFFFFFFFD8w = a - 48w + 8w /\
     a + 0xFFFFFFFFFFFFFFE0w = a - 48w + 16w /\ a + 0xFFFFFFFFFFFFFFE8w = a - 48w + 24w /\
     a + 0xFFFFFFFFFFFFFFF0w = a - 48w + 32w /\ a + 0xFFFFFFFFFFFFFFF8w = a - 48w + 40w` by
    (gen_tac >> simp []) >>
  imp_res_tac stack_aligned >>
  `aligned 3 (s.REG 0w)` by (match_mp_tac aligned_dword >> first_assum ACCEPT_TAC) >>
  `aligned 3 (s.REG 0w + 16w)` by (imp_res_tac words_aligned >> first_assum ACCEPT_TAC) >>
  match_mp_tac (folded prologue) >>
  qpat_assum `!a:word64. _ /\ _` (fn th => rewrite_tac [th]) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (rpt gen_tac >> strip_tac >>
      `!k. k + 8 <= 48 ==> ~ym_region (s.SP_EL0 - 48w + n2w k) 8 x` by
        (rpt strip_tac >> `ym_region (s.SP_EL0 - 48w) 48 x` by
           (match_mp_tac region_inside >> qexistsl_tac [`k`, `8`] >> asm_rewrite_tac [] >> simp_tac std_ss []) >>
         metis_tac []) >>
      pop_assum (fn th => map_every (fn k => mp_tac (SPEC k th)) [``0:num``, ``8:num``, ``16:num``, ``24:num``, ``32:num``, ``40:num``]) >>
      simp_tac std_ss [WORD_ADD_0]) >>
  qx_gen_tac `t` >> strip_tac >>
  qspecl_then [`s`, `contexts`, `data`, `d`, `t`] mp_tac scan_starts >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
  match_mp_tac scan_loop >>
  qexistsl_tac [`LENGTH contexts`, `contexts`, `data`, `t`, `d`, `contexts`, `[]`, `[]`, `d`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- rewrite_tac [] >>
  rpt strip_tac >> match_mp_tac scan_finishes >> qexists_tac `t` >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED
val _ = export_theory();
