open HolKernel Parse boolLib bossLib arithmeticTheory listTheory wordsTheory wordsLib;
open combinTheory alignmentTheory arm8_stepTheory YugoArm8Theory MachineTheory;
val _ = new_theory "CabacMemory";

Definition stored_def:
  stored m p q r cell (byte:word8) x y z =
    put_dword (put_dword (put_dword ((cell =+ byte) m) p x) q y) r (z:word64)
End
Theorem byte_in_span:
  !(b:word64) n i. i < n /\ n < 2 ** 63 ==> ym_region b n (b + n2w i)
Proof
  rpt strip_tac >> simp_tac std_ss [ym_region_def, WORD_ADD_SUB2] >>
  `i < 2 ** 64` by (`(2:num) ** 63 < 2 ** 64` by EVAL_TAC >> decide_tac) >>
  fs [dimword_64]
QED
Theorem stored_other:
  !m p q r cell byte x y z a.
    a <> cell /\ ~ym_region p 8 a /\ ~ym_region q 8 a /\ ~ym_region r 8 a ==>
    stored m p q r cell byte x y z a = m a
Proof
  rpt strip_tac >> asm_simp_tac std_ss [stored_def, put_dword_other, APPLY_UPDATE_THM]
QED
Theorem stored_words:
  !m p q r cell byte x y z.
    (!a. ym_region q 8 a ==> ~ym_region p 8 a) /\ (!a. ym_region r 8 a ==> ~ym_region p 8 a) /\
    (!a. ym_region r 8 a ==> ~ym_region q 8 a) ==>
    mem_dword (stored m p q r cell byte x y z) p = x /\
    mem_dword (stored m p q r cell byte x y z) q = y /\
    mem_dword (stored m p q r cell byte x y z) r = z
Proof
  rpt strip_tac >> rewrite_tac [stored_def, put_dword_same]
  >- (irule EQ_TRANS >> qexists_tac `mem_dword (put_dword ((cell =+ byte) m) p x) p` >>
      conj_tac >- (irule mem_dword_other >> metis_tac [put_dword_other]) >>
      rewrite_tac [put_dword_same])
  >- (irule EQ_TRANS >> qexists_tac `mem_dword (put_dword (put_dword ((cell =+ byte) m) p x) q y) q` >>
      conj_tac >- (irule mem_dword_other >> metis_tac [put_dword_other]) >>
      rewrite_tac [put_dword_same])
QED
Theorem stored_bytes:
  !m p q r b (l:word8 list) index byte x y z.
    index < LENGTH l /\ LENGTH l < 2 ** 63 /\ ym_view m b l /\
    (!a. ym_region b (LENGTH l) a ==> ~ym_region p 8 a /\ ~ym_region q 8 a /\ ~ym_region r 8 a) ==>
    ym_view (stored m p q r (b + n2w index) byte x y z) b (LUPDATE byte index l)
Proof
  rewrite_tac [view_bytes, LENGTH_LUPDATE] >> rpt strip_tac >>
  `ym_region b (LENGTH l) (b + n2w i)` by metis_tac [byte_in_span] >>
  res_tac >> asm_simp_tac std_ss [stored_def, put_dword_other, APPLY_UPDATE_THM, EL_LUPDATE] >>
  `(b + n2w index = b + n2w i) <=> (i = index)` by
    (rewrite_tac [WORD_EQ_ADD_LCANCEL] >> eq_tac >> strip_tac >> asm_rewrite_tac [] >>
     `i < 2 ** 64 /\ index < 2 ** 64` by
       (`(2:num) ** 63 < 2 ** 64` by EVAL_TAC >> decide_tac) >>
     fs [n2w_11, dimword_64]) >>
  Cases_on `i = index` >> asm_simp_tac std_ss []
QED
val _ = export_theory();
