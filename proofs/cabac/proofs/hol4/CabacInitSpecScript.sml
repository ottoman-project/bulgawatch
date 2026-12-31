open HolKernel Parse boolLib bossLib arithmeticTheory CabacSpecTheory CabacAlgTheory;
val _ = new_theory "CabacInitSpec";
Definition initial_decoder_def:
  initial_decoder bits p = <| range := 510; offset := bits_value bits p 9; position := p + 9 |>
End
Definition allowed_start_def:
  allowed_start bits p <=> bits_value bits p 9 <> 510 /\ bits_value bits p 9 <> 511
End
val _ = export_theory();
