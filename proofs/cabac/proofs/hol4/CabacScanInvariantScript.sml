open HolKernel Parse boolLib bossLib arithmeticTheory listTheory rich_listTheory wordsTheory wordsLib;
open combinTheory pairTheory alignmentTheory arm8Theory arm8_stepTheory YugoExecTheory YugoArm8Theory MachineTheory;
open CabacMemoryTheory CabacSpecTheory CabacAlgTheory CabacStepTheory CabacRowsTheory CabacTableTheory CabacStreamTheory;
open CabacWindowTheory CabacRefillReferenceTheory CabacCorrectTheory CabacReserveTheory;
open CabacScanSpecTheory CabacScanFrameTheory CabacScanLoopTheory;
val _ = new_theory "CabacScanInvariant";
val _ = intLib.deprecate_int ();
val _ = hide "flags";  (* a constructor of the ARMv8 model *)

Definition context_ok_def:
  context_ok c <=> c.pStateIdx < 64 /\ c.valMPS < 2
End
Definition in_contexts_def:
  in_contexts (s0:arm8_state) count x <=> ym_region (s0.REG 2w) count x \/ ym_region (s0.REG 14w) count x
End
Definition world_def:
  world (s0:arm8_state) pc data count (d0:decoder) <=>
    count < 2 ** 62 /\ s0.REG 13w = n2w count /\
    aligned 3 (s0.REG 6w) /\
    (!k. k < 128 ==> mem_dword s0.MEM (s0.REG 6w + n2w k << 3) = EL k cabac_rows) /\
    ym_view s0.MEM (s0.REG 4w) (data:word8 list) /\ LENGTH data < 2 ** 60 /\
    (d0.position + 14 * (count - 1)) DIV 8 + 8 <= LENGTH data /\
    (!x. ym_region (s0.REG 2w) count x ==> ~ym_region (s0.REG 14w) count x) /\
    (!x. in_contexts s0 count x ==> ~ym_region pc 720 x) /\
    (!x. in_contexts s0 count x ==> ~ym_region (s0.REG 4w) (LENGTH data) x) /\
    (!k x. k < 128 /\ in_contexts s0 count x ==> ~ym_region (s0.REG 6w + n2w k << 3) 8 x)
End
Definition holds_def:
  holds (s0:arm8_state) (m:word64 -> word8) contexts <=>
    (!j. j < LENGTH contexts ==>
       m (s0.REG 2w + n2w j) = context_byte (FST (EL j contexts)) /\
       m (s0.REG 14w + n2w j) = context_byte (SND (EL j contexts))) /\
    !a. ~in_contexts s0 (LENGTH contexts) a ==> m a = s0.MEM a
End
Definition changed_def:
  changed = [1w; 5w; 7w; 8w; 9w; 10w; 11w; 12w; 15w; 16w; 17w; 19w; 20w; 21w; 22w; 23w] : word5 list
End
Definition reading_def:
  reading data s0 pc d limit (s:arm8_state) <=>
    ready pc s /\ frame changed s0 s /\ reads (stream data) d (s.REG 8w) (s.REG 9w) (w2n (s.REG 10w)) /\
    w2n (s.REG 10w) <= limit /\ d.position = w2n (s.REG 11w) + w2n (s.REG 10w) /\
    w2n (s.REG 11w) + 55 <= 8 * LENGTH data
End
Definition scanning_def:
  scanning data s0 pc d0 contexts limit flags seen d rest (s:arm8_state) <=>
    reading data s0 pc d limit s /\ scanned (stream data) d0 contexts flags seen d rest /\
    s.REG 15w = n2w (LENGTH flags) /\ s.REG 16w = 0x8000000000000000w >>> LENGTH flags /\
    s.REG 12w = flag_mask flags /\ holds s0 s.MEM (seen ++ rest) /\
    EVERY (\(a,b). context_ok a /\ context_ok b) rest /\ d.position <= d0.position + 14 * LENGTH flags
End
Definition finished_def:
  finished data s0 pc d0 contexts (t:arm8_state) <=>
    ?flags d contexts1.
      read_significance (stream data) d0 contexts = (flags, d, contexts1) /\
      reading data s0 pc d 55 t /\ t.PC = pc + 0x2b4w /\ holds s0 t.MEM contexts1 /\ t.REG 12w = flag_mask flags
End

Theorem frame_inside:
  !a b s t. frame a s t /\ (!q. MEM q a ==> MEM q b) ==> frame b s t
Proof
  rewrite_tac [frame_def] >> metis_tac []
QED
Theorem frame_joins:
  !a b s t u. frame b s t /\ frame a t u /\ (!q. MEM q a ==> MEM q b) ==> frame b s u
Proof
  rewrite_tac [frame_def] >> metis_tac []
QED
Theorem reading_kept:
  !data s0 pc d limit s regs t.
    reading data s0 pc d limit s /\ ready pc t /\ frame regs s t /\ (!q. MEM q regs ==> MEM q changed) /\
    ~MEM 8w regs /\ ~MEM 9w regs /\ ~MEM 10w regs /\ ~MEM 11w regs ==> reading data s0 pc d limit t
Proof
  rewrite_tac [reading_def] >> rpt gen_tac >> strip_tac >>
  `t.REG 8w = s.REG 8w /\ t.REG 9w = s.REG 9w /\ t.REG 10w = s.REG 10w /\ t.REG 11w = s.REG 11w` by
    metis_tac [frame_def] >>
  asm_rewrite_tac [] >> metis_tac [frame_joins]
QED
Theorem reading_weaker:
  !data s0 pc d limit more s. reading data s0 pc d limit s /\ limit <= more ==> reading data s0 pc d more s
Proof
  rewrite_tac [reading_def] >> rpt strip_tac >> asm_rewrite_tac [] >> decide_tac
QED
Theorem reading_fixed:
  !data s0 pc d limit s. reading data s0 pc d limit s ==>
    s.REG 0w = s0.REG 0w /\ s.REG 2w = s0.REG 2w /\ s.REG 4w = s0.REG 4w /\ s.REG 6w = s0.REG 6w /\
    s.REG 13w = s0.REG 13w /\ s.REG 14w = s0.REG 14w
Proof
  rewrite_tac [reading_def, frame_def, changed_def] >> rpt strip_tac >> first_x_assum irule >> EVAL_TAC
QED

Theorem one_decode:
  !data s0 pc d limit s c model bin d1 c1.
    reading data s0 pc d limit s /\ context_ok c /\ model = EL (w2n (context_byte c)) cabac_rows /\
    limit + 7 <= 55 /\ decode_decision (stream data) d c = (bin, d1, c1) ==>
    ?r1 gap1 n picked.
      decode_word (s.REG 8w) (s.REG 9w) model = (r1, gap1, n, picked) /\
      0x8000000000000000w <=+ s.REG 8w /\ bin < 2 /\ w2w picked = context_byte c1 /\
      (word_bit 16 picked <=> bin = 1) /\ d1.position <= d.position + 7 /\
      !t. ready pc t /\ frame [1w; 8w; 9w; 10w; 20w; 21w; 22w; 23w] s t /\ t.REG 8w = r1 /\ t.REG 9w = gap1 /\
          t.REG 10w = s.REG 10w + n2w n ==> reading data s0 pc d1 (limit + 7) t
Proof
  rewrite_tac [context_ok_def] >> rpt gen_tac >> strip_tac >>
  `row_for model c` by metis_tac [shipped_rows] >>
  `?r1 gap1 n picked. decode_word (s.REG 8w) (s.REG 9w) model = (r1,gap1,n,picked)` by metis_tac [PAIR] >>
  qpat_x_assum `reading _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [reading_def, reads_def]) >>
  `w2n (s.REG 10w) + 7 <= 55` by decide_tac >>
  qspecl_then [`stream data`, `d`, `c`, `s.REG 8w`, `s.REG 9w`, `model`, `w2n (s.REG 10w)`] mp_tac decode_word_correct >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_assum `decode_word _ _ _ = _` (fn th => rewrite_tac [th]) >>
  qpat_assum `decode_decision _ _ _ = _` (fn th => rewrite_tac [th]) >>
  simp_tac bool_ss [LET_THM, UNCURRY_DEF] >> strip_tac >>
  qexistsl_tac [`r1`, `gap1`, `n`, `picked`] >>
  qpat_x_assum `model = _` kall_tac >>
  asm_rewrite_tac [] >> rpt conj_tac
  >- (asm_rewrite_tac [WORD_LS] >> irule LESS_EQ_TRANS >> qexists_tac `256 * 2 ** 55` >>
      conj_tac >- EVAL_TAC >> asm_rewrite_tac [LE_MULT_RCANCEL])
  >- decide_tac >>
  rpt strip_tac >> rewrite_tac [reading_def, reads_def] >>
  `t.REG 11w = s.REG 11w` by (qpat_x_assum `frame _ s t` mp_tac >> rewrite_tac [frame_def] >>
    strip_tac >> first_x_assum irule >> EVAL_TAC) >>
  `w2n (s.REG 10w + n2w n) = w2n (s.REG 10w) + n` by
    (`n < 18446744073709551616 /\ w2n (s.REG 10w) + n < 18446744073709551616` by decide_tac >>
     asm_simp_tac std_ss [word_add_def, w2n_n2w, dimword_64]) >>
  EVERY (map (fn q => qpat_assum q (fn th => rewrite_tac [th]))
    [`t.REG 8w = _`, `t.REG 9w = _`, `t.REG 10w = _`, `t.REG 11w = _`, `w2n (_ + _) = _`]) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY decide_tac >>
  irule frame_joins >> qexistsl_tac [`[1w; 8w; 9w; 10w; 20w; 21w; 22w; 23w]`, `s`] >> asm_rewrite_tac [] >>
  simp_tac std_ss [changed_def, MEM] >> metis_tac []
QED

Theorem context_place:
  !(b:word64) n i. i < n /\ n < 2 ** 62 ==> ym_region b n (b + n2w i)
Proof
  rpt strip_tac >> irule byte_in_span >> full_simp_tac std_ss [] >> decide_tac
QED
Theorem place_eq:
  !(b:word64) n i j. i < n /\ j < n /\ n < 2 ** 62 ==> (b + n2w i = b + n2w j <=> i = j)
Proof
  rpt strip_tac >> full_simp_tac std_ss [WORD_EQ_ADD_LCANCEL, n2w_11, dimword_64] >>
  `i < 18446744073709551616 /\ j < 18446744073709551616` by decide_tac >> asm_simp_tac std_ss []
QED
Theorem el_middle:
  !seen (x:'a) y rest j. EL j (seen ++ x :: rest) = if j = LENGTH seen then x else EL j (seen ++ y :: rest)
Proof
  rpt gen_tac >> Cases_on `j = LENGTH seen`
  >- asm_simp_tac std_ss [EL_LENGTH_APPEND, NULL_DEF, HD] >>
  Cases_on `j < LENGTH seen` >> asm_simp_tac std_ss [EL_APPEND1] >>
  `LENGTH seen <= j /\ j - LENGTH seen = SUC (j - LENGTH seen - 1)` by decide_tac >>
  asm_simp_tac std_ss [EL_APPEND2] >> pop_assum SUBST1_TAC >> rewrite_tac [EL, TL]
QED
Theorem store_place:
  !(b:word64) c n m (byte:word8) i.
    i < n /\ n < 2 ** 62 /\ (!x. ym_region b n x ==> ~ym_region c n x) ==>
    (!j. j < n ==> (b + n2w i =+ byte) m (b + n2w j) = if i = j then byte else m (b + n2w j)) /\
    (!j. j < n ==> (b + n2w i =+ byte) m (c + n2w j) = m (c + n2w j)) /\
    !a. ~ym_region b n a ==> (b + n2w i =+ byte) m a = m a
Proof
  rpt gen_tac >> strip_tac >>
  `!a. ~ym_region b n a ==> (b + n2w i =+ byte) m a = m a` by
    (rpt strip_tac >> rewrite_tac [APPLY_UPDATE_THM] >> metis_tac [context_place]) >>
  rpt conj_tac >> rpt strip_tac
  >- (`b + n2w i = b + n2w j <=> i = j` by (irule place_eq >> qexists_tac `n` >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
      asm_rewrite_tac [APPLY_UPDATE_THM])
  >- metis_tac [context_place]
  >- metis_tac []
QED
Theorem holds_length:
  !s0 m contexts. holds s0 m contexts <=>
    let n = LENGTH contexts in
    (!j. j < n ==> m (s0.REG 2w + n2w j) = context_byte (FST (EL j contexts))) /\
    (!j. j < n ==> m (s0.REG 14w + n2w j) = context_byte (SND (EL j contexts))) /\
    !a. ~in_contexts s0 n a ==> m a = s0.MEM a
Proof
  rewrite_tac [holds_def, LET_THM] >> BETA_TAC >> metis_tac []
QED
val el_pair = INST_TYPE [alpha |-> ``:context # context``] el_middle;
Theorem holds_store:
  !s0 m seen sig last rest c n.
    holds s0 m (seen ++ (sig, last) :: rest) /\ n = LENGTH seen + SUC (LENGTH rest) /\ n < 2 ** 62 /\
    (!x. ym_region (s0.REG 2w) n x ==> ~ym_region (s0.REG 14w) n x) ==>
    holds s0 ((s0.REG 2w + n2w (LENGTH seen) =+ context_byte c) m) (seen ++ (c, last) :: rest) /\
    holds s0 ((s0.REG 14w + n2w (LENGTH seen) =+ context_byte c) m) (seen ++ (sig, c) :: rest)
Proof
  rpt gen_tac >> strip_tac >>
  `!x. LENGTH (seen ++ x :: rest) = n` by asm_simp_tac std_ss [LENGTH_APPEND, LENGTH] >>
  `LENGTH seen < n` by decide_tac >>
  `!x. ym_region (s0.REG 14w) n x ==> ~ym_region (s0.REG 2w) n x` by metis_tac [] >>
  qpat_x_assum `n = _` kall_tac >>
  qspecl_then [`s0.REG 2w`, `s0.REG 14w`, `n`, `m`, `context_byte c`, `LENGTH seen`] mp_tac store_place >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  qspecl_then [`s0.REG 14w`, `s0.REG 2w`, `n`, `m`, `context_byte c`, `LENGTH seen`] mp_tac store_place >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  ntac 2 strip_tac >>
  qpat_x_assum `holds _ _ _` mp_tac >> asm_rewrite_tac [holds_length, LET_THM, in_contexts_def, DE_MORGAN_THM] >>
  BETA_TAC >> strip_tac >>
  `EL (LENGTH seen) (seen ++ (sig, last) :: rest) = (sig, last)` by
    simp_tac std_ss [EL_LENGTH_APPEND, NULL_DEF, HD] >>
  `!j. LENGTH seen = j <=> j = LENGTH seen` by decide_tac >>
  rpt conj_tac >> rpt strip_tac >> TRY (res_tac >> asm_rewrite_tac [] >> NO_TAC) >>
  asm_simp_tac bool_ss [] >>
  FIRST (map (fn t => CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [Q.SPECL [`seen`, t, `(sig,last)`] el_pair])) >>
      Cases_on `j = LENGTH seen` >> asm_simp_tac bool_ss [FST, SND] >> NO_TAC)
    [`(c,last)`, `(sig,c)`])
QED
Theorem holds_table:
  !s0 pc data count d0 m contexts c. world s0 pc data count d0 /\ holds s0 m contexts /\ LENGTH contexts = count /\
    context_ok c ==>
    mem_dword m (s0.REG 6w + w2w (context_byte c) << 3) = EL (w2n (context_byte c)) cabac_rows /\
    ~word_bit 7 (context_byte c)
Proof
  rewrite_tac [world_def, holds_def, context_ok_def] >> rpt gen_tac >> strip_tac >>
  qabbrev_tac `k = 2 * c.pStateIdx + c.valMPS` >>
  `k < 128` by (qunabbrev_tac `k` >> decide_tac) >>
  `context_byte c = n2w k` by (qunabbrev_tac `k` >> rewrite_tac [context_byte_def]) >>
  `w2n (n2w k : word8) = k /\ w2w (n2w k : word8) = n2w k : word64` by
    (`k < 256` by decide_tac >> asm_simp_tac std_ss [w2n_n2w, dimword_8, w2w_def]) >>
  asm_rewrite_tac [] >> conj_tac
  >- (`mem_dword m (s0.REG 6w + n2w k << 3) = mem_dword s0.MEM (s0.REG 6w + n2w k << 3)` suffices_by metis_tac [] >>
      irule mem_dword_other >> metis_tac [])
  >- (`BIT 7 k <=> F` suffices_by simp [word_bit_n2w] >>
      simp [bitTheory.BIT_def, bitTheory.BITS_THM, LESS_DIV_EQ_ZERO])
QED
Theorem holds_input:
  !s0 pc data count d0 m contexts. world s0 pc data count d0 /\ holds s0 m contexts /\ LENGTH contexts = count ==>
    ym_view m (s0.REG 4w) data
Proof
  rewrite_tac [world_def, holds_def, view_bytes] >> rpt strip_tac >>
  `ym_region (s0.REG 4w) (LENGTH data) (s0.REG 4w + n2w i)` by
    (irule byte_in_span >> full_simp_tac std_ss [] >> decide_tac) >>
  `~in_contexts s0 (LENGTH contexts) (s0.REG 4w + n2w i)` by metis_tac [] >> metis_tac []
QED
Theorem refill_reading:
  !data s0 pc d l s count d0 contexts limit word regs t.
    reading data s0 pc d l s /\ world s0 pc data count d0 /\ holds s0 s.MEM contexts /\ LENGTH contexts = count /\
    d.position DIV 8 + 8 <= LENGTH data /\ limit <= 55 /\ word = n2w limit /\
    ready pc t /\ frame regs s t /\ (!q. MEM q regs ==> MEM q changed) /\ ~MEM 8w regs /\
    t.REG 9w = (if word <+ s.REG 10w then refill_word (s.REG 9w)
       (swap (mem_dword s.MEM (s.REG 4w + (s.REG 11w + s.REG 10w) >>> 3))) (s.REG 11w + s.REG 10w)
       else s.REG 9w) /\
    t.REG 10w = (if word <+ s.REG 10w then 0w else s.REG 10w) /\
    t.REG 11w = (if word <+ s.REG 10w then s.REG 11w + s.REG 10w else s.REG 11w) ==>
    reading data s0 pc d limit t
Proof
  rpt strip_tac >>
  `ym_view s.MEM (s0.REG 4w) data` by metis_tac [holds_input] >>
  `s.REG 4w = s0.REG 4w` by metis_tac [reading_fixed] >>
  `LENGTH data < 2 ** 60` by metis_tac [world_def] >>
  qpat_x_assum `reading _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [reading_def, reads_def]) >>
  `t.REG 8w = s.REG 8w` by metis_tac [frame_def] >>
  `d.position < 2 ** 64` by
    (`d.position DIV 8 < 2 ** 60` by decide_tac >> full_simp_tac std_ss [DIV_LT_X] >> decide_tac) >>
  `w2n (s.REG 11w + s.REG 10w) = d.position` by
    (qpat_assum `d.position = _` (fn th => rewrite_tac [word_add_def, GSYM th, w2n_n2w, dimword_64]) >>
     irule LESS_MOD >> qpat_x_assum `d.position < _` mp_tac >> simp_tac std_ss []) >>
  `d.position + 55 <= 8 * LENGTH data` by
    (assume_tac (Q.SPEC `d.position` (MATCH_MP DIVISION (DECIDE ``0 < 8n``))) >>
     qpat_x_assum `_ + 8 <= LENGTH data` mp_tac >> pop_assum mp_tac >> rpt (pop_assum kall_tac) >> decide_tac) >>
  `w2n (t.REG 11w) + 55 <= 8 * LENGTH data` by
    (qpat_assum `t.REG 11w = _` (fn th => rewrite_tac [th]) >> COND_CASES_TAC >>
     TRY (qpat_assum `w2n (_ + _) = _` (fn th => rewrite_tac [th])) >> first_assum ACCEPT_TAC) >>
  `swap (mem_dword s.MEM (s.REG 4w + (s.REG 11w + s.REG 10w) >>> 3)) =
     ygx_bytes_word (TAKE 8 (DROP (d.position DIV 8) data))` by
    (rewrite_tac [byte_address] >> qpat_assum `w2n (_ + _) = _` (fn th => rewrite_tac [th]) >>
     qpat_assum `s.REG 4w = _` (fn th => rewrite_tac [th]) >>
     irule swapped_load >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qspecl_then [`word`, `s.REG 9w`, `s.REG 10w`, `s.REG 11w`, `data`,
    `ygx_bytes_word (TAKE 8 (DROP (d.position DIV 8) data))`, `d.range`, `d.offset`, `d.position`,
    `t.REG 9w`, `t.REG 10w`, `t.REG 11w`] mp_tac refilled_window >>
  impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
      >- (rewrite_tac [refilled_parts, PAIR_EQ] >>
          qpat_x_assum `swap _ = _` (fn th => rewrite_tac [GSYM th]) >>
          rpt conj_tac >> first_assum (ACCEPT_TAC o SYM))
      >- (strip_tac >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> REFL_TAC)) >>
  `w2n (n2w limit : word64) = limit` by
    (`limit < 18446744073709551616` by decide_tac >> asm_simp_tac std_ss [w2n_n2w, dimword_64]) >>
  qpat_x_assum `word = _` (fn th => rewrite_tac [WORD_LS, th]) >>
  qpat_x_assum `w2n (n2w limit) = _` (fn th => rewrite_tac [th]) >> strip_tac >>
  rewrite_tac [reading_def, reads_def] >> qpat_assum `t.REG 8w = _` (fn th => rewrite_tac [th]) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  irule frame_joins >> qexistsl_tac [`regs`, `s`] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED
val _ = export_theory();
