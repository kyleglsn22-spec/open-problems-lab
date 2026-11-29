import Lab.Hayashi.Pow

/-!
# HQ-1: kernel checks on the connecting paths
-/

namespace OpenProblemsLab.Hayashi

open Equiv

set_option maxRecDepth 100000

/-- One step of a path: conjugate by `w_l = gA l * c₀ * (gA l)⁻¹` or by its inverse. -/
def wv (l : Fin 24) : Γ := gA l * c0 * (gA l)⁻¹

/-- One step of a path, in the group. -/
def stepG (s : Fin 24 × Bool) (x : Γ) : Γ :=
  if s.2 then (wv s.1)⁻¹ * x * wv s.1 else wv s.1 * x * (wv s.1)⁻¹

/-- Apply a path (in list order). -/
def applyPath (p : List (Fin 24 × Bool)) (x : Γ) : Γ := p.foldl (fun x s => stepG s x) x

/-- The paths reach every generator conjugate of `c₀`. -/
theorem paths_ok : ∀ j : Fin 24,
    val4 (applyPath (paths j) c0) = val4 (gA j * c0 * (gA j)⁻¹) := by
  decide +kernel

end OpenProblemsLab.Hayashi
