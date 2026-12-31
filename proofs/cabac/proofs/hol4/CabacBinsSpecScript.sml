open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory intLib CabacSpecTheory CabacBypassSpecTheory;
val _ = new_theory "CabacBinsSpec";
val _ = intLib.deprecate_int ();

Definition valid_context_def:
  valid_context c <=> c.pStateIdx < 64 /\ c.valMPS < 2
End
Definition decode_with_def:
  decode_with bits d cs i =
    let (bin, d1, c1) = decode_decision bits d (EL i cs) in (bin, d1, LUPDATE c1 i cs)
End
Definition decode_three_def:
  decode_three bits d cs i j k =
    let (a, d1, cs1) = decode_with bits d cs i in
    let (b, d2, cs2) = decode_with bits d1 cs1 j in
    let (c, d3, cs3) = decode_with bits d2 cs2 k in
      (4 * a + 2 * b + c, d3, cs3)
End
Definition decode_pair_def:
  decode_pair bits d cs i j =
    let (a, d1, cs1) = decode_with bits d cs i in
      if a = 0 then (0, d1, cs1)
      else let (b, d2, cs2) = decode_with bits d1 cs1 j in (1 + b, d2, cs2)
End
(* The first bin of coeff_abs_level_minus1. When it is 0 the level is 1, and coeff_sign_flag follows: the value
   is 1 or -1. When it is 1 the caller goes on with the level: the value is 0. *)
Definition decode_unit_def:
  decode_unit bits d c =
    let (bin, d1, c1) = decode_decision bits d c in
      if bin <> 0 then (0i, d1, c1)
      else let (sign, d2) = decode_bypass bits d1 in ((if sign = 0 then 1i else ~1i), d2, c1)
End
Definition decode_bypasses_def:
  (decode_bypasses bits d 0 = (0 : num, d)) /\
  (decode_bypasses bits d (SUC n) =
    let (v, d1) = decode_bypasses bits d n in
    let (b, d2) = decode_bypass bits d1 in (2 * v + b, d2))
End
val _ = export_theory();
