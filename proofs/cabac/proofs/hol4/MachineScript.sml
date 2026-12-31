open HolKernel Parse boolLib bossLib arithmeticTheory listTheory wordsTheory wordsLib blastLib;
open combinTheory alignmentTheory arm8Theory arm8_stepTheory;
open YugoExecTheory YugoArm8Theory;
val _ = new_theory "Machine";

Theorem run_next:
  !code exits pc cur next off w post.
    MEM (off,w) code /\ ym_word cur.MEM pc (off,w) /\ cur.PC = pc + n2w off /\
    EVERY (\e. pc + n2w off <> pc + n2w e) exits /\
    NextStateARM8 cur = SOME next /\
    (?n t. ym_steps code exits pc n next t /\ post t) ==>
    ?n t. ym_steps code exits pc n cur t /\ post t
Proof
  rpt strip_tac >> qexistsl_tac [`SUC n`, `t`] >> asm_rewrite_tac [ym_steps_def] >>
  conj_tac >- (rewrite_tac [EXISTS_MEM] >> qexists_tac `(off,w)` >> asm_simp_tac std_ss []) >>
  asm_simp_tac std_ss [] >>
  `~EXISTS (\e. pc + n2w off = pc + n2w e) exits` by
    (fs [EXISTS_MEM, EVERY_MEM] >> metis_tac []) >>
  asm_simp_tac std_ss []
QED
Theorem run_return:
  !code exits pc cur next off w post.
    MEM (off,w) code /\ ym_word cur.MEM pc (off,w) /\ cur.PC = pc + n2w off /\
    MEM off exits /\ NextStateARM8 cur = SOME next /\ post next ==>
    ?n t. ym_steps code exits pc n cur t /\ post t
Proof
  rpt strip_tac >> qexistsl_tac [`SUC 0`, `next`] >> asm_rewrite_tac [ym_steps_def] >>
  conj_tac >- (rewrite_tac [EXISTS_MEM] >> qexists_tac `(off,w)` >> asm_simp_tac std_ss []) >>
  `EXISTS (\e. pc + n2w off = pc + n2w e) exits` by
    (rewrite_tac [EXISTS_MEM] >> qexists_tac `off` >> asm_simp_tac std_ss []) >>
  asm_simp_tac std_ss []
QED

Theorem word_kept:
  !m k pc size off w.
    (!a. ym_region pc size a ==> k a = m a) /\ off + 4 <= size /\ size < 2 ** 64 /\
    ym_word m pc (off,w) ==> ym_word k pc (off,w)
Proof
  rpt strip_tac >>
  `!j. j < 4 ==> k (pc + n2w off + n2w j) = m (pc + n2w off + n2w j)` by
    (rpt strip_tac >> first_x_assum irule >>
     `off + j < 2 ** 64` by decide_tac >>
     `pc + n2w off + n2w j - pc = n2w (off + j)` by
       (rewrite_tac [GSYM WORD_ADD_ASSOC, word_add_n2w] >> simp_tac std_ss [WORD_ADD_SUB2]) >>
     asm_rewrite_tac [ym_region_def] >> fs [dimword_64]) >>
  first_assum (qspec_then `0` mp_tac) >> first_assum (qspec_then `1` mp_tac) >>
  first_assum (qspec_then `2` mp_tac) >> first_x_assum (qspec_then `3` mp_tac) >>
  fs [ym_word_def]
QED
Theorem code_kept:
  !m k pc size code.
    EVERY (ym_word m pc) code /\ (!a. ym_region pc size a ==> k a = m a) /\ size < 2 ** 64 /\
    EVERY (\(off,w). off + 4 <= size) code ==> EVERY (ym_word k pc) code
Proof
  rewrite_tac [EVERY_MEM] >> rpt strip_tac >> Cases_on `e` >> res_tac >>
  irule word_kept >> qexistsl_tac [`m`, `size`] >> fs []
QED

Theorem separate_apart:
  !a n b m x. ym_separate a n b m /\ w2n a + n <= 2 ** 64 /\ w2n b + m <= 2 ** 64 /\
    ym_region a n x ==> ~ym_region b m x
Proof
  rpt gen_tac >> rewrite_tac [ym_separate_def, ym_region_def] >> rpt strip_tac >>
  `!p k. w2n p + k <= 2 ** 64 /\ w2n (x - p) < k ==>
     w2n p <= w2n x /\ w2n x < w2n p + k` by
    (rpt gen_tac >> strip_tac >>
     `x = p + (x - p)` by simp_tac std_ss [WORD_SUB_ADD2] >>
     `w2n p + w2n (x - p) < dimword (:64)` by (rewrite_tac [dimword_64] >> fs []) >>
     `w2n x = w2n p + w2n (x - p)` by metis_tac [w2n_add_2] >>
     decide_tac) >>
  res_tac >> decide_tac
QED

Definition put_dword_def:
  put_dword (m:word64 -> word8) a (v:word64) =
    (a + 7w =+ (63 >< 56) v) ((a + 6w =+ (55 >< 48) v) ((a + 5w =+ (47 >< 40) v)
    ((a + 4w =+ (39 >< 32) v) ((a + 3w =+ (31 >< 24) v) ((a + 2w =+ (23 >< 16) v)
    ((a + 1w =+ (15 >< 8) v) ((a =+ (7 >< 0) v) m)))))))
End
Theorem region_byte:
  !(a:word64) j. j < 8 ==> ym_region a 8 (a + n2w j)
Proof
  rpt strip_tac >> simp_tac std_ss [ym_region_def, WORD_ADD_SUB2] >> simp [dimword_64]
QED
Theorem put_dword_other:
  !m a v x. ~ym_region a 8 x ==> put_dword m a v x = m x
Proof
  rpt strip_tac >>
  `!j. j < 8 ==> x <> a + n2w j` by metis_tac [region_byte] >>
  `x <> a /\ x <> a + 1w /\ x <> a + 2w /\ x <> a + 3w /\ x <> a + 4w /\ x <> a + 5w /\
   x <> a + 6w /\ x <> a + 7w` by
    (rpt conj_tac >> TRY (first_x_assum irule >> simp_tac std_ss []) >>
     first_x_assum (qspec_then `0` mp_tac) >> simp_tac std_ss [WORD_ADD_0]) >>
  asm_simp_tac std_ss [put_dword_def, APPLY_UPDATE_THM]
QED
Theorem put_dword_same:
  !m a v. mem_dword (put_dword m a v) a = v
Proof
  rpt gen_tac >> simp_tac std_ss [mem_dword_def, put_dword_def, APPLY_UPDATE_THM] >>
  simp [] >> BBLAST_TAC
QED
Theorem mem_dword_other:
  !m k a. (!x. ym_region a 8 x ==> k x = m x) ==> mem_dword k a = mem_dword m a
Proof
  rpt strip_tac >>
  `!j. j < 8 ==> k (a + n2w j) = m (a + n2w j)` by metis_tac [region_byte] >>
  `k a = m a` by (first_x_assum (qspec_then `0` mp_tac) >> simp_tac std_ss [WORD_ADD_0]) >>
  asm_simp_tac std_ss [mem_dword_def]
QED
Theorem view_dword:
  !m a v. ym_view m a [v:word64] <=> mem_dword m a = v
Proof
  rpt gen_tac >> simp [ym_view_def, dimindex_64] >>
  `!x:num. x < 1 <=> x = 0` by decide_tac >>
  asm_simp_tac std_ss [EL, HD, mem_dword_def] >>
  `GENLIST (\j. m (a + n2w j)) 8 =
     [m a; m (a + 1w); m (a + 2w); m (a + 3w); m (a + 4w); m (a + 5w); m (a + 6w); m (a + 7w)] : word8 list` by
    (EVAL_TAC >> simp_tac std_ss [WORD_ADD_0]) >>
  asm_simp_tac std_ss [ygx_bytes_word_def, REVERSE_DEF, APPEND, FOLDL] >>
  match_mp_tac (PROVE [] ``x = y ==> (v = x <=> y = v)``) >> BBLAST_TAC
QED
Theorem view_bytes:
  !m a xs:word8 list. ym_view m a xs <=> !i. i < LENGTH xs ==> EL i xs = m (a + n2w i)
Proof
  `!b:word8. (0w:word8 @@ b) : word8 = b` by BBLAST_TAC >>
  simp [ym_view_def, ygx_bytes_word_def] >> EVAL_TAC >> asm_simp_tac std_ss []
QED
Theorem aligned_dword:
  !a:word64. w2n a MOD 8 = 0 ==> aligned 3 a
Proof
  simp [aligned_w2n]
QED
val _ = export_theory();
