open HolKernel boolLib YugoArm8Theory CabacRefillLib;
val _ = new_theory "CabacRefill48";
Theorem refill_48 = refill (48, y_step_2ereserve_5f48_arm8_code_def, y_step_2ereserve_5f48_arm8_returns_def);
val _ = export_theory();
