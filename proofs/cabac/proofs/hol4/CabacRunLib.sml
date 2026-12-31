(* Runs an exported rule in program order: each step is simplified by itself, and its result goes into the rest.
   The simplifier alone looks at every later step, of every branch, again after each step. *)
structure CabacRunLib =
struct
open HolKernel boolLib bossLib pairTheory;
fun follow ths tm =
  let
    val simp = QCONV (SIMP_CONV bool_ss ths)
    fun take tm = (HO_REWR_CONV UNWIND_THM2 ORELSEC HO_REWR_CONV UNWIND_THM1) tm
    fun go tm =
      if is_exists tm andalso is_conj (snd (dest_exists tm)) then
        (BINDER_CONV (LAND_CONV simp) THENC (fn t => (take THENC go) t handle HOL_ERR _ => REFL t)) tm
      else if is_cond tm then
        (RATOR_CONV (RATOR_CONV (RAND_CONV simp)) THENC
         (fn t => ((REWR_CONV (CONJUNCT1 (SPEC_ALL COND_CLAUSES)) ORELSEC REWR_CONV (CONJUNCT2 (SPEC_ALL COND_CLAUSES))) THENC go) t
                  handle HOL_ERR _ => REFL t)) tm
      else simp tm
  in go tm end;
fun run_tac rule ths = gen_tac >> CONV_TAC (LAND_CONV (REWR_CONV rule)) >>
  ASSUM_LIST (fn asl => CONV_TAC (LAND_CONV (follow (ths @ asl)))) >> rewrite_tac [FST, SND] >>
  (REFL_TAC ORELSE MATCH_ACCEPT_TAC EQ_SYM_EQ);
end
