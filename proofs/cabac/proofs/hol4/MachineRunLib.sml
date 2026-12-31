structure MachineRunLib =
struct
open HolKernel Parse boolLib bossLib arithmeticTheory listTheory wordsTheory wordsLib blastLib;
open combinTheory pairTheory alignmentTheory arm8Theory arm8_stepTheory;
open YugoExecTheory YugoArm8Theory YugoArm8StepsTheory MachineTheory CabacValuesTheory;

fun step_of {rewrites, replaced} w = let
    val hex = StringCvt.padLeft #"0" 8 (Arbnumcore.toHexString (wordsSyntax.uint_of_word w |> Arbnum.fromInt)
                |> String.map Char.toLower)
    val th = case List.find (fn (h,_) => h = hex) replaced of
        SOME (_, own) => SPEC_ALL own
      | NONE => DB.fetch "YugoArm8Steps" ("ym_step_" ^ hex)
    val s = ``s:arm8_state``
    val free = filter (fn v => not (aconv v s)) (free_vars (concl th))
  in GENL free th
     |> SIMP_RULE std_ss [optionTheory.SOME_11, PAIR_EQ, GSYM AND_IMP_INTRO, UNWIND_FORALL_THM1,
          UNWIND_FORALL_THM2]
     |> REWRITE_RULE (WORD_ADD_0 :: ExtendValue_0 :: GSYM put_dword_def :: carry_set :: rewrites)
     |> GEN s |> (fn th => (Thm.delete_proof th; th)) end;

val record_ss = std_ss ++ simpLib.type_ssfrag ``:arm8_state`` ++ simpLib.type_ssfrag ``:ProcState``;
val address_eq = simpLib.conv_ss {name = "register", trace = 2, key = SOME ([], ``(a:word5) = b``),
  conv = K (K wordsLib.word_EQ_CONV)};
val run_ss = record_ss ++ address_eq;

val byte_eval = CONV_RULE (DEPTH_CONV (fn t =>
  if can (match_term ``w2w (x:word32) : word8``) t then EVAL t else NO_CONV t));
fun once f = let val kept = ref NONE in fn () => case !kept of
    SOME th => th | NONE => let val th = f () in kept := SOME th; th end end;
type kernel = {code : term, returns : term, returns_def : thm, size : int, jumps : thm list,
               steps : (int * term * (unit -> thm)) list};
fun kernel {code_def, returns_def, size, jumps, rewrites, replaced} : kernel =
  {code = lhs (concl code_def), returns = lhs (concl returns_def), returns_def = returns_def,
   size = size, jumps = jumps,
   steps = code_def |> concl |> rhs |> listSyntax.dest_list |> fst
     |> map (fn t => let val (a,b) = pairSyntax.dest_pair t
          in (numSyntax.int_of_term a, b, once (fn () => step_of {rewrites = rewrites, replaced = replaced} b)) end)};
fun code_bytes code_term every (at, w) = let
    val here = pairSyntax.mk_pair (numSyntax.term_of_int at, w)
    val mem = EQT_ELIM (EVAL ``MEM ^here ^code_term``)
    val word = MATCH_MP (REWRITE_RULE [EVERY_MEM] every) mem
  in (mem, word, byte_eval (REWRITE_RULE [ym_word_def] word)) end;
fun aligned_at at = prove (``aligned 2 (pc:word64) ==> aligned 2 (pc + n2w ^(numSyntax.term_of_int at))``,
  rewrite_tac [aligned_extract] >> BBLAST_TAC);
fun next_at at = prove (``(pc:word64) + n2w ^(numSyntax.term_of_int at) + 4w =
    pc + n2w ^(numSyntax.term_of_int (at + 4))``,
  rewrite_tac [GSYM WORD_ADD_ASSOC, word_add_n2w] >> simp_tac std_ss []);

fun side_condition th t = EQT_ELIM (SIMP_CONV run_ss [th] t);
fun not_return returns_def = EQT_ELIM o SIMP_CONV (std_ss ++ wordsLib.WORD_ss)
  [returns_def, EVERY_DEF, WORD_EQ_ADD_LCANCEL, n2w_11, dimword_64];
fun is_return returns_def = EQT_ELIM o SIMP_CONV std_ss [returns_def, MEM];

fun advance (k:kernel) (at, w, th) (asl, g) = let
    val {code = code_term, returns = returns_term, returns_def, size, jumps, ...} = k
    val last = at = size - 4
    val (vars, body) = strip_exists g
    val (run, wanted) = dest_conj body
    val cur = List.nth (snd (strip_comb run), 4)
    val post = mk_abs (List.last vars, wanted)
    val mem = rhs (concl (QCONV (SIMP_CONV run_ss []) ``^cur.MEM``))
    val pc = List.nth (snd (strip_comb run), 2)
    val every = case List.find (fn f => aconv (concl f) ``EVERY (ym_word ^mem ^pc) ^code_term``) (map ASSUME asl) of
        SOME f => f
      | NONE => raise mk_HOL_ERR "Cabac" "advance" ("no code for memory " ^ term_to_string mem)
    val (member, word, bytes) = code_bytes code_term every (at, w)
    val facts = map ASSUME (filter (fn t => not (is_forall t orelse can (match_term ``EVERY f l``) t
      orelse markerSyntax.is_abbrev t)) asl)
    val aligned2 = MATCH_MP (aligned_at at) (ASSUME ``aligned 2 ^pc``)
    val step = SIMP_RULE run_ss (APPLY_UPDATE_THM :: bytes :: aligned2 :: next_at at :: jumps @ facts) (SPEC cur (th ()))
    (* HOL4's proof-recording kernel would keep every step of the simplifier until the end. *)
    val _ = app Thm.delete_proof [step, member, word, bytes]
    val _ = if is_eq (concl step) then () else
      raise mk_HOL_ERR "Cabac" "advance" ("at " ^ Int.toString at ^ ": " ^ thm_to_string step)
    val next = rand (rhs (concl step))
    val rule = BETA_RULE (ISPECL [code_term, returns_term, pc, cur, next, numSyntax.term_of_int at, w, post]
      (if last then run_return else run_next))
    val conditions = strip_conj (fst (dest_imp (concl rule)))
    fun nth k = List.nth (conditions, k)
    val here = side_condition TRUTH (nth 2)
    val proofs = [member, side_condition word (nth 1), here,
      if last then is_return returns_def (nth 3) else not_return returns_def (nth 3), step]
    (* The simplifier may have reordered the fields of the starting state. *)
    val stepped = if aconv (lhs (nth 4)) (lhs (concl step)) then step
      else TRANS (QCONV (SIMP_CONV run_ss []) (lhs (nth 4))) step
    val proofs = map (fn (th, t) => EQ_MP (ALPHA (concl th) t) th)
      (ListPair.zip (List.take (proofs, 4) @ [stepped], List.take (conditions, 5)))
    val rest = list_mk_conj (List.drop (conditions, 5))
  in ([(asl, rest)], fn ths => MP rule (LIST_CONJ (proofs @ ths))) end;

fun kept_tac ({code = code_term, size, ...}:kernel) pc mem = `EVERY (ym_word ^mem ^pc) ^code_term` by
  (irule code_kept >> qexistsl_tac [`s.MEM`, `^(numSyntax.term_of_int size)`] >> asm_rewrite_tac [] >>
   rpt conj_tac >>
   ((rpt strip_tac >> res_tac >> asm_simp_tac bool_ss [put_dword_other, APPLY_UPDATE_THM] >> NO_TAC)
    ORELSE (EVAL_TAC >> NO_TAC)));
fun name_result at (asl, g) = let
    val (_, body) = strip_exists g
    val cur = List.nth (snd (strip_comb (fst (dest_conj body))), 4)
    val regs = rhs (concl (QCONV (SIMP_CONV run_ss []) ``^cur.REG``))
    val value = snd (combinSyntax.dest_update (fst (dest_comb regs)))
    val simple = is_var value orelse wordsSyntax.is_word_literal value
      orelse can (match_term ``(s:arm8_state).REG r``) value
  in if simple then ALL_TAC (asl, g)
     else markerLib.ABBREV_TAC (mk_eq (mk_var ("v" ^ Int.toString at, type_of value), value)) (asl, g)
  end handle _ => ALL_TAC (asl, g);
fun run_to (k:kernel) (first, last) = EVERY (map (fn i => advance k i >> name_result (#1 i))
  (List.filter (fn (a,_,_) => first <= a andalso a <= last) (#steps k)));
fun keep k (asl, g) = let
    val (_, body) = strip_exists g
    val run = snd (strip_comb (fst (dest_conj body)))
    val (pc, cur) = (List.nth (run, 2), List.nth (run, 4))
  in kept_tac k pc (rhs (concl (QCONV (SIMP_CONV run_ss []) ``^cur.MEM``))) (asl, g) end;


fun jump (from, to) = let
    val distance = if to >= from then numSyntax.term_of_int (to - from)
      else numSyntax.mk_numeral (Arbnum.- (Arbnum.pow (Arbnum.two, Arbnum.fromInt 64), Arbnum.fromInt (from - to)))
  in prove (``(pc:word64) + n2w ^(numSyntax.term_of_int from) + n2w ^distance = pc + n2w ^(numSyntax.term_of_int to)``,
    rewrite_tac [GSYM WORD_ADD_ASSOC, word_add_n2w, WORD_EQ_ADD_LCANCEL, n2w_11, dimword_64] >>
    simp_tac arith_ss []) end;
fun start_at at =
  `s with <| PC := pc + n2w ^(numSyntax.term_of_int at); REG := s.REG; MEM := s.MEM |> = s` by
    simp [arm8_state_component_equality] >>
  pop_assum (fn th => CONV_TAC (STRIP_QUANT_CONV (LAND_CONV (RATOR_CONV (RAND_CONV
    (K (SYM th)))))));
val start =
  qpat_x_assum `ym_environment _` (strip_assume_tac o REWRITE_RULE [ym_environment_def]) >>
  `s with <| PC := s.PC + 0w; REG := s.REG; MEM := s.MEM |> = s` by
    simp [arm8_state_component_equality] >>
  pop_assum (fn th => CONV_TAC (STRIP_QUANT_CONV (LAND_CONV (RATOR_CONV (RAND_CONV
    (K (SYM th)))))));
end
