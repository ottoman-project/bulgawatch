(* Run in examples/l3-machine-code/arm8/step: ../../../../bin/hol --quiet < unaligned_load.sml
   f86e686f is `ldr x15, [x3, x14]`. The only theorem is for an aligned address, although the model
   allows any address when SCTLR_EL1.A is clear. ym_environment does not mention SCTLR_EL1.A. *)
val _ = load "arm8_stepLib";
arm8_stepLib.arm8_step_hex "f86e686f";
