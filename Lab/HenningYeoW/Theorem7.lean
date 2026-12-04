import Lab.HenningYeoW.Basic

/-!
# The reweighted Theorem 6 bound

`Theorem6Bound`: `32 τ ≤ 8 n + 7 m + 1 h`. `Lab.HenningYeoW.Theorem6` proves it
(`theorem6K`) for hypergraphs in class `K` (no nonempty 3-regular sub-hypergraph).
-/

namespace OpenProblemsLab.HYW

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α]

/-- The reweighted Theorem 6 bound `32 τ ≤ 8 n + 7 m + 1 h`. -/
def Theorem6Bound (α : Type*) [DecidableEq α] : Prop :=
  ∀ E : Finset (Finset α), IsL3 E → F7Free E →
    ∃ T : Finset α, IsTransversal E T ∧ 32 * T.card ≤ wt E

end OpenProblemsLab.HYW
