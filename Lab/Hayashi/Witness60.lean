import Lab.Hayashi.Witness210b

/-!
# HQ-1: kernel checks for the point of period 60
-/

namespace OpenProblemsLab.Hayashi

open Equiv

set_option maxRecDepth 100000

theorem y60_60 : E 9 * val4 y60.1 = val4 y60.1 * E 9 := by decide +kernel
theorem y210_210 : E 0 * val4 y210.1 = val4 y210.1 * E 0 := by decide +kernel
theorem y60_30 : val4 (c0 ^ 30 * y60.1 * (c0 ^ 30)⁻¹) ≠ val4 y60.1 := by decide +kernel
theorem y60_20 : val4 (c0 ^ 20 * y60.1 * (c0 ^ 20)⁻¹) ≠ val4 y60.1 := by decide +kernel
theorem y60_12 : val4 (c0 ^ 12 * y60.1 * (c0 ^ 12)⁻¹) ≠ val4 y60.1 := by decide +kernel

end OpenProblemsLab.Hayashi
