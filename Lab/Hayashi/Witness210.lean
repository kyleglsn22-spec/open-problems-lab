import Lab.Hayashi.Quandle

/-!
# HQ-1: kernel checks for the point of period 210
-/

namespace OpenProblemsLab.Hayashi

open Equiv

set_option maxRecDepth 100000

theorem y210_105 : val4 (c0 ^ 105 * y210.1 * (c0 ^ 105)⁻¹) ≠ val4 y210.1 := by decide +kernel

end OpenProblemsLab.Hayashi
