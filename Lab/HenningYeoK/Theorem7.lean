import Lab.HenningYeoK.Basic

/-!
# The reweighted Theorem 6 bound

`Theorem6Bound`: `17000 τ ≤ 4009 n + 3990 m + 983 h`. `Lab.HenningYeoK.Theorem6` proves it
(`theorem6K`) for hypergraphs in class `K` (no nonempty 3-regular sub-hypergraph).
-/

namespace OpenProblemsLab.HYK

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α]

/-- The reweighted Theorem 6 bound `17000 τ ≤ 4009 n + 3990 m + 983 h`. -/
def Theorem6Bound (α : Type*) [DecidableEq α] : Prop :=
  ∀ E : Finset (Finset α), IsL3 E → F7Free E →
    ∃ T : Finset α, IsTransversal E T ∧ 17000 * T.card ≤ wt E

end OpenProblemsLab.HYK
