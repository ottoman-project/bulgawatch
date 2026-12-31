(* Run in examples/l3-machine-code/arm8/step: ../../../../bin/hol --quiet < clz_model.sml
   dac0122f is `clz x15, x17`. The model answers CountLeadingSignBits, which is CLS. *)
val _ = load "arm8_stepLib";
arm8_stepLib.arm8_step_hex "dac0122f";
