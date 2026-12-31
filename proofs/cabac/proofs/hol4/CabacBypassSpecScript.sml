open HolKernel Parse boolLib bossLib arithmeticTheory CabacSpecTheory;
val _ = new_theory "CabacBypassSpec";

Definition decode_bypass_def:
  decode_bypass bits d =
    let offset = 2 * d.offset + bit_at bits d.position in
      if d.range <= offset then
        (1 : num, <| range := d.range; offset := offset - d.range; position := d.position + 1 |>)
      else (0, <| range := d.range; offset := offset; position := d.position + 1 |>)
End
(* Clause 9.3.3.2.4, DecodeTerminate. After a one, decoding ends without renormalization. *)
Definition decode_terminate_def:
  decode_terminate bits d =
    let range = d.range - 2 in
      if range <= d.offset then (1 : num, <| range := range; offset := d.offset; position := d.position |>)
      else (0, renorm bits <| range := range; offset := d.offset; position := d.position |>)
End
val _ = export_theory();
