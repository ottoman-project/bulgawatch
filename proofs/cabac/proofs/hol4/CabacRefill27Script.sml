open HolKernel boolLib YugoArm8Theory CabacRefillLib;
val _ = new_theory "CabacRefill27";
Theorem refill_27 = refill (27, y_step_2ereserve_5f27_arm8_code_def, y_step_2ereserve_5f27_arm8_returns_def);
val _ = export_theory();
