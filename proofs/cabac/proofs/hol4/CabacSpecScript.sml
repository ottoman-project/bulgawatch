open HolKernel Parse boolLib bossLib arithmeticTheory listTheory;
val _ = new_theory "CabacSpec";

Datatype:
  decoder = <| range : num; offset : num; position : num |>
End
Datatype:
  context = <| pStateIdx : num; valMPS : num |>
End
Definition bit_at_def:
  bit_at (bits : num -> bool) p = if bits p then 1 else 0 : num
End

Definition range_tab_lps_def:
  range_tab_lps = [
    [128;176;208;240]; [128;167;197;227]; [128;158;187;216]; [123;150;178;205];
    [116;142;169;195]; [111;135;160;185]; [105;128;152;175]; [100;122;144;166];
    [95;116;137;158]; [90;110;130;150]; [85;104;123;142]; [81;99;117;135];
    [77;94;111;128]; [73;89;105;122]; [69;85;100;116]; [66;80;95;110];
    [62;76;90;104]; [59;72;86;99]; [56;69;81;94]; [53;65;77;89];
    [51;62;73;85]; [48;59;69;80]; [46;56;66;76]; [43;53;63;72];
    [41;50;59;69]; [39;48;56;65]; [37;45;54;62]; [35;43;51;59];
    [33;41;48;56]; [32;39;46;53]; [30;37;43;50]; [29;35;41;48];
    [27;33;39;45]; [26;31;37;43]; [24;30;35;41]; [23;28;33;39];
    [22;27;32;37]; [21;26;30;35]; [20;24;29;33]; [19;23;27;31];
    [18;22;26;30]; [17;21;25;28]; [16;20;23;27]; [15;19;22;25];
    [14;18;21;24]; [14;17;20;23]; [13;16;19;22]; [12;15;18;21];
    [12;14;17;20]; [11;14;16;19]; [11;13;15;18]; [10;12;15;17];
    [10;12;14;16]; [9;11;13;15]; [9;11;12;14]; [8;10;12;14];
    [8;9;11;13]; [7;9;11;12]; [7;9;10;12]; [7;8;10;11];
    [6;8;9;11]; [6;7;9;10]; [6;7;8;9]; [2;2;2;2]] : num list list
End
Definition trans_idx_lps_def:
  trans_idx_lps = [
    0; 0; 1; 2; 2; 4; 4; 5; 6; 7; 8; 9; 9; 11; 11; 12;
    13; 13; 15; 15; 16; 16; 18; 18; 19; 19; 21; 21; 22; 22; 23; 24;
    24; 25; 26; 26; 27; 27; 28; 29; 29; 30; 30; 30; 31; 32; 32; 33;
    33; 33; 34; 34; 35; 35; 35; 36; 36; 36; 37; 37; 37; 38; 38; 63] : num list
End
Definition trans_idx_mps_def:
  trans_idx_mps s = if s < 62 then s + 1 else s : num
End

Definition renorm_def:
  renorm bits d =
    if 0 < d.range /\ d.range < 256 then
      renorm bits <| range := 2 * d.range;
                     offset := 2 * d.offset + bit_at bits d.position;
                     position := d.position + 1 |>
    else d
Termination
  WF_REL_TAC `measure (\(b,d). 256 - d.range)` >> simp []
End

Definition decode_decision_def:
  decode_decision bits d c =
    let q = (d.range DIV 64) MOD 4;
        lps = EL q (EL c.pStateIdx range_tab_lps);
        range = d.range - lps
    in
      if range <= d.offset then
        (1 - c.valMPS,
         renorm bits <| range := lps; offset := d.offset - range; position := d.position |>,
         <| pStateIdx := EL c.pStateIdx trans_idx_lps;
            valMPS := if c.pStateIdx = 0 then 1 - c.valMPS else c.valMPS |>)
      else
        (c.valMPS,
         renorm bits <| range := range; offset := d.offset; position := d.position |>,
         <| pStateIdx := trans_idx_mps c.pStateIdx; valMPS := c.valMPS |>)
End
val _ = export_theory();
