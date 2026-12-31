open HolKernel Parse boolLib bossLib arithmeticTheory listTheory rich_listTheory wordsTheory wordsLib blastLib;
open combinTheory pairTheory alignmentTheory arm8Theory arm8_stepTheory YugoArm8Theory;
open CabacSpecTheory CabacStepTheory CabacRowsTheory CabacStreamTheory CabacScanSpecTheory CabacScanFrameTheory CabacScanLoopTheory;
open CabacScanDecodeTheory CabacScanRefillTheory CabacScanLoadTheory CabacScanGlueTheory CabacScanInvariantTheory CabacScanMeaningTheory;
val _ = new_theory "CabacScanJoin";
val _ = intLib.deprecate_int ();
val _ = hide "flags";
Definition leads_def:
  leads pc (s:arm8_state) post <=>
    ?k u. ym_steps y_scan_2escan_arm8_code y_scan_2escan_arm8_returns pc k s u /\ post u
End
val folded = REWRITE_RULE [GSYM leads_def] o BETA_RULE;
Theorem flag_word:
  !p:word64. word_bit 16 (w2w p : word32) = word_bit 16 p
Proof
  blastLib.BBLAST_TAC
QED
Theorem half_marked:
  !data s0 pc d0 contexts limit flags seen d d1 sig sig1 last rest s t.
    half data s0 pc d0 contexts limit flags seen d d1 sig sig1 last rest (flag_mask flags) s /\
    ready pc t /\ frame [12w] s t /\ t.MEM = s.MEM /\ t.REG 12w = s.REG 12w || s.REG 16w ==>
    half data s0 pc d0 contexts limit flags seen d d1 sig sig1 last rest (flag_mask (flags ++ [T])) t
Proof
  rpt gen_tac >> rewrite_tac [half_def] >> strip_tac >> rewrite_tac [mask_more] >>
  `t.REG 15w = s.REG 15w /\ t.REG 16w = s.REG 16w` by
    (conj_tac >> irule frame_reg >> qexists_tac `[12w]` >> asm_rewrite_tac [] >> EVAL_TAC) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY (asm_rewrite_tac [] >> NO_TAC) >>
  match_mp_tac reading_kept >> qexistsl_tac [`s`, `[12w]`] >> asm_rewrite_tac [changed_def, MEM] >>
  EVAL_TAC >> metis_tac []
QED
Theorem scanning_kept:
  !data s0 pc d0 contexts limit flags seen d rest s t regs.
    scanning data s0 pc d0 contexts limit flags seen d rest s /\ ready pc t /\ frame regs s t /\ t.MEM = s.MEM /\
    EVERY (\q. MEM q [1w; 5w; 7w; 17w; 19w; 20w; 21w; 22w; 23w]) regs ==>
    scanning data s0 pc d0 contexts limit flags seen d rest t
Proof
  rpt gen_tac >> rewrite_tac [scanning_def, EVERY_MEM] >> BETA_TAC >> strip_tac >>
  `!q. MEM q regs ==> MEM q changed` by
    (rpt strip_tac >> res_tac >> qpat_x_assum `MEM q _` mp_tac >> simp_tac std_ss [changed_def, MEM] >> metis_tac []) >>
  `~MEM 8w regs /\ ~MEM 9w regs /\ ~MEM 10w regs /\ ~MEM 11w regs /\ ~MEM 12w regs /\ ~MEM 15w regs /\
   ~MEM 16w regs` by (rpt conj_tac >> strip_tac >> res_tac >> pop_assum mp_tac >> EVAL_TAC) >>
  `t.REG 12w = s.REG 12w /\ t.REG 15w = s.REG 15w /\ t.REG 16w = s.REG 16w` by metis_tac [frame_reg] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY (asm_rewrite_tac [] >> NO_TAC) >>
  metis_tac [reading_kept]
QED
Theorem ends_third_insignificant:
  !data s0 pc d0 contexts limit flags seen d d1 sig sig1 last s t.
    half data s0 pc d0 contexts limit flags seen d d1 sig sig1 last [] (flag_mask flags) s /\
    decode_decision (stream data) d sig = (0, d1, sig1) /\ limit <= 55 /\
    ready pc t /\ frame [12w; 15w; 16w] s t /\ t.MEM = s.MEM /\
    t.REG 12w = s.REG 12w || s.REG 16w >>> 1 /\ t.PC = pc + 0x2b4w ==>
    finished data s0 pc d0 contexts t
Proof
  rpt gen_tac >> rewrite_tac [half_def] >> strip_tac >> rewrite_tac [finished_def] >>
  qexistsl_tac [`(flags ++ [F]) ++ [T]`, `d1`, `seen ++ [(sig1,last)]`] >> rpt conj_tac
  >- metis_tac [scanned_insignificant, scanned_all]
  >- (`reading data s0 pc d1 limit t` suffices_by metis_tac [reading_weaker] >>
      match_mp_tac reading_kept >> qexistsl_tac [`s`, `[12w; 15w; 16w]`] >> asm_rewrite_tac [changed_def, MEM] >>
  EVAL_TAC >> metis_tac [])
  >- first_assum ACCEPT_TAC
  >- asm_rewrite_tac []
  >- asm_rewrite_tac [mask_more, next_place]
QED
Theorem ends_third_significant:
  !data s0 pc d0 contexts limit flags seen d d1 d2 sig sig1 last last1 s t bin ends.
    both data s0 pc d0 contexts limit flags seen d d2 sig sig1 last last1 [] (flag_mask (flags ++ [T])) s /\
    decode_decision (stream data) d sig = (bin, d1, sig1) /\ bin <> 0 /\
    decode_decision (stream data) d1 last = (ends, d2, last1) /\ ends <> 1 /\ limit <= 55 /\
    ready pc t /\ frame [12w; 15w; 16w] s t /\ t.MEM = s.MEM /\
    t.REG 12w = s.REG 12w || s.REG 16w >>> 1 /\ t.PC = pc + 0x2b4w ==>
    finished data s0 pc d0 contexts t
Proof
  rpt gen_tac >> rewrite_tac [both_def] >> strip_tac >> rewrite_tac [finished_def] >>
  qexistsl_tac [`(flags ++ [T]) ++ [T]`, `d2`, `seen ++ [(sig1,last1)]`] >> rpt conj_tac
  >- metis_tac [scanned_significant, scanned_all]
  >- (`reading data s0 pc d2 limit t` suffices_by metis_tac [reading_weaker] >>
      match_mp_tac reading_kept >> qexistsl_tac [`s`, `[12w; 15w; 16w]`] >> asm_rewrite_tac [changed_def, MEM] >>
  EVAL_TAC >> metis_tac [])
  >- first_assum ACCEPT_TAC
  >- asm_rewrite_tac []
  >- (once_rewrite_tac [mask_more] >> asm_rewrite_tac [next_place])
QED

fun reg n = wordsSyntax.mk_wordii (n, 5);
val num = numSyntax.term_of_int;
val accept = rpt conj_tac >> TRY (first_assum ACCEPT_TAC);
fun position_tac {rS, rL, decodeS, decodeL, significant, insignificant, last, not_last, onF, onT} =
  `?bin d1 sig1. decode_decision (stream data) d sig = (bin,d1,sig1)` by metis_tac [PAIR] >>
  `?ends d2 last1. decode_decision (stream data) d1 last = (ends,d2,last1)` by metis_tac [PAIR] >>
  `ready pc s` by metis_tac [scanning_def, reading_def] >>
  qspecl_then [`data`, `s0`, `pc`, `d0`, `contexts`, `limit`, `flags`, `seen`, `d`, `sig`, `last`, `rest`, `s`,
    `s.REG ^(reg rS)`, `bin`, `d1`, `sig1`] mp_tac decode_first >>
  (impl_tac >- (accept >> decide_tac)) >> strip_tac >>
  match_mp_tac (folded decodeS) >> qexistsl_tac [`r1`, `gap1`, `n`, `picked`] >> accept >>
  qx_gen_tac `t1` >> strip_tac >>
  `half data s0 pc d0 contexts (limit + 7) flags seen d d1 sig sig1 last rest (flag_mask flags) t1` by
    (first_x_assum match_mp_tac >> accept) >>
  `word_bit 16 (w2w (t1.REG 1w) : word32) <=> bin = 1` by asm_rewrite_tac [flag_word] >>
  `t1.REG ^(reg rL) = s.REG ^(reg rL) /\ t1.REG 7w = s.REG 7w /\ t1.REG 19w = s.REG 19w` by
    (rpt conj_tac >> irule frame_reg >> qexists_tac `[1w; 8w; 9w; 10w; 20w; 21w; 22w; 23w]` >>
     asm_rewrite_tac [] >> EVAL_TAC) >>
  reverse (Cases_on `bin = 1`)
  >- (`bin = 0` by decide_tac >> pop_assum SUBST_ALL_TAC >>
      match_mp_tac (folded insignificant) >> accept >- asm_rewrite_tac [] >>
      qx_gen_tac `t2` >> strip_tac >> onF) >>
  match_mp_tac (folded significant) >> accept >- asm_rewrite_tac [] >>
  qx_gen_tac `t2` >> strip_tac >>
  `half data s0 pc d0 contexts (limit + 7) flags seen d d1 sig sig1 last rest (flag_mask (flags ++ [T])) t2` by
    metis_tac [half_marked] >>
  `t2.REG ^(reg rL) = t1.REG ^(reg rL) /\ t2.REG 7w = t1.REG 7w /\ t2.REG 19w = t1.REG 19w` by
    (rpt conj_tac >> irule frame_reg >> qexists_tac `[12w]` >> asm_rewrite_tac [] >> EVAL_TAC) >>
  qspecl_then [`data`, `s0`, `pc`, `d0`, `contexts`, `limit + 7`, `flags`, `seen`, `d`, `d1`, `sig`, `sig1`, `last`,
    `rest`, `flag_mask (flags ++ [T])`, `t2`, `t2.REG ^(reg rL)`, `ends`, `d2`, `last1`] mp_tac decode_second >>
  (impl_tac >- (accept >> TRY decide_tac >> asm_rewrite_tac [])) >>
  disch_then (qx_choosel_then [`r2`, `gap2`, `n2`, `picked2`] strip_assume_tac) >>
  match_mp_tac (folded decodeL) >> qexistsl_tac [`r2`, `gap2`, `n2`, `picked2`] >> accept >>
  qx_gen_tac `t3` >> strip_tac >>
  `both data s0 pc d0 contexts (limit + 7 + 7) flags seen d d2 sig sig1 last last1 rest (flag_mask (flags ++ [T])) t3` by
    (first_x_assum match_mp_tac >> accept) >>
  `word_bit 16 (w2w (t3.REG 1w) : word32) <=> ends = 1` by asm_rewrite_tac [flag_word] >>
  `t3.REG 7w = t2.REG 7w /\ t3.REG 19w = t2.REG 19w` by
    (rpt conj_tac >> irule frame_reg >> qexists_tac `[1w; 8w; 9w; 10w; 20w; 21w; 22w; 23w]` >>
     asm_rewrite_tac [] >> EVAL_TAC) >>
  `bin <> 0 /\ limit + 7 + 7 <= 55 /\ limit + 7 + 7 = limit + 14` by decide_tac >>
  Cases_on `ends = 1`
  >- (qpat_x_assum `ends = 1` SUBST_ALL_TAC >>
      match_mp_tac (folded last) >> accept >- asm_rewrite_tac [] >>
      qx_gen_tac `t4` >> strip_tac >> qpat_x_assum `!t. finished _ _ _ _ _ t ==> _` match_mp_tac >>
      metis_tac [ends_last]) >>
  match_mp_tac (folded not_last) >> accept >- asm_rewrite_tac [] >>
  qx_gen_tac `t4` >> strip_tac >> onT;
val moved = `(!q. MEM q [15w; 16w : word5] ==> MEM q changed) /\ ~MEM 8w [15w; 16w : word5] /\
    ~MEM 9w [15w; 16w : word5] /\ ~MEM 10w [15w; 16w : word5] /\ ~MEM 11w [15w; 16w : word5] /\
    ~MEM 12w [15w; 16w : word5]` by (EVAL_TAC >> metis_tac []);
fun kept_models (a, b) = [QUOTE (a ^ ".REG 7w = " ^ b ^ ".REG 7w /\\ " ^ a ^ ".REG 19w = " ^ b ^ ".REG 19w")] by
  (conj_tac >> irule frame_reg >> qexists_tac `[15w; 16w]` >> asm_rewrite_tac [] >> EVAL_TAC);
val goes_F = moved >> kept_models ("t2", "t1") >>
  `scanning data s0 pc d0 contexts (limit + 7) (flags ++ [F]) (seen ++ [(sig1,last)]) d1 rest t2` by
    (match_mp_tac goes_on_insignificant >> qexistsl_tac [`d`, `sig`, `t1`, `[15w; 16w]`] >> accept) >>
  `scanning data s0 pc d0 contexts (limit + 14) (flags ++ [F]) (seen ++ [(sig1,last)]) d1 rest t2` by
    (pop_assum mp_tac >> rewrite_tac [scanning_def] >> strip_tac >> accept >>
     irule reading_weaker >> qexists_tac `limit + 7` >> asm_rewrite_tac [] >> decide_tac) >>
  first_x_assum match_mp_tac >> qexistsl_tac [`F`, `(sig1,last)`, `d1`] >> accept >> asm_rewrite_tac [];
val goes_T = moved >> kept_models ("t4", "t3") >>
  `scanning data s0 pc d0 contexts (limit + 14) (flags ++ [T]) (seen ++ [(sig1,last1)]) d2 rest t4` by
    (qpat_x_assum `limit + 7 + 7 = _` (SUBST_ALL_TAC) >>
     match_mp_tac goes_on_significant >> qexistsl_tac [`d`, `d1`, `sig`, `last`, `t3`, `[15w; 16w]`, `bin`, `ends`] >> accept) >>
  first_x_assum match_mp_tac >> qexistsl_tac [`T`, `(sig1,last1)`, `d2`] >> accept >> asm_rewrite_tac [];
fun position (name, at, next, r as {rS, rL, ...}) = save_thm (name, prove (
  ``!data s0 pc d0 contexts limit flags seen d sig last rest s post.
      world s0 pc data (LENGTH contexts) d0 /\
      scanning data s0 pc d0 contexts limit flags seen d ((sig,last) :: rest) s /\
      s.PC = pc + n2w ^(num at) /\ limit + 14 <= 55 /\
      s.REG ^(reg rS) = EL (w2n (context_byte sig)) cabac_rows /\
      s.REG ^(reg rL) = EL (w2n (context_byte last)) cabac_rows /\
      (!t. finished data s0 pc d0 contexts t ==> leads pc t post) /\
      (!t flag pair d1. scanning data s0 pc d0 contexts (limit + 14) (flags ++ [flag]) (seen ++ [pair]) d1 rest t /\
         t.PC = pc + n2w ^(num next) /\ t.REG 7w = s.REG 7w /\ t.REG 19w = s.REG 19w ==> leads pc t post) ==>
      leads pc s post``,
  rpt strip_tac >> position_tac r));
val first_position = position ("first_position", 0x9c, 0x130, {rS = 1, rL = 5, decodeS = decode_at_156, decodeL = decode_at_228,
  significant = first_significant, insignificant = first_insignificant, last = first_last, not_last = first_not_last,
  onF = goes_F, onT = goes_T});
val second_position = position ("second_position", 0x130, 0x2c, {rS = 7, rL = 19, decodeS = decode_at_304, decodeL = decode_at_376,
  significant = second_significant, insignificant = second_insignificant, last = second_last, not_last = second_not_last,
  onF = goes_F, onT = goes_T});
Theorem third_position:
  !data s0 pc d0 contexts limit flags seen d sig last rest s post.
    world s0 pc data (LENGTH contexts) d0 /\ rest = [] /\
    scanning data s0 pc d0 contexts limit flags seen d ((sig,last) :: rest) s /\
    s.PC = pc + 0x214w /\ limit + 14 <= 55 /\
    s.REG 1w = EL (w2n (context_byte sig)) cabac_rows /\ s.REG 5w = EL (w2n (context_byte last)) cabac_rows /\
    (!t. finished data s0 pc d0 contexts t ==> leads pc t post) ==> leads pc s post
Proof
  rpt strip_tac >> position_tac {rS = 1, rL = 5, decodeS = decode_at_532, decodeL = decode_at_604,
    significant = third_significant, insignificant = third_insignificant, last = third_last, not_last = third_not_last,
    onF = first_x_assum match_mp_tac >> match_mp_tac ends_third_insignificant >>
      qexistsl_tac [`limit + 7`, `flags`, `seen`, `d`, `d1`, `sig`, `sig1`, `last`, `t1`] >> accept >>
      TRY decide_tac >> qpat_x_assum `rest = []` (SUBST_ALL_TAC) >> first_assum ACCEPT_TAC,
    onT = first_x_assum match_mp_tac >> match_mp_tac ends_third_significant >>
      qexistsl_tac [`limit + 7 + 7`, `flags`, `seen`, `d`, `d1`, `d2`, `sig`, `sig1`, `last`, `last1`, `t3`, `bin`, `ends`] >>
      accept >> qpat_x_assum `rest = []` (SUBST_ALL_TAC) >> first_assum ACCEPT_TAC}
QED
val _ = export_theory();
