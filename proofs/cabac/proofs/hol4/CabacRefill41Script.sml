open HolKernel boolLib YugoArm8Theory CabacRefillLib;
val _ = new_theory "CabacRefill41";
Theorem refill_41 = refill (41, y_step_2ereserve_5f41_arm8_code_def, y_step_2ereserve_5f41_arm8_returns_def);
val _ = export_theory();
