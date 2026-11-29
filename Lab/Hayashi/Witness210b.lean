import Lab.Hayashi.Witness210

/-!
# HQ-1: more kernel checks for the point of period 210
-/

namespace OpenProblemsLab.Hayashi

open Equiv

set_option maxRecDepth 100000

theorem y210_70 : val4 (c0 ^ 70 * y210.1 * (c0 ^ 70)⁻¹) ≠ val4 y210.1 := by decide +kernel
theorem y210_42 : val4 (c0 ^ 42 * y210.1 * (c0 ^ 42)⁻¹) ≠ val4 y210.1 := by decide +kernel
theorem y210_30 : val4 (c0 ^ 30 * y210.1 * (c0 ^ 30)⁻¹) ≠ val4 y210.1 := by decide +kernel

end OpenProblemsLab.Hayashi
