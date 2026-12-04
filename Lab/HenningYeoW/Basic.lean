import Lab.HenningYeo.Claim44

/-!
# Henning–Yeo with weights `8/7/1`: the weight

The reweighted version of `Lab.HenningYeo` (namespace `OpenProblemsLab.HYW`). Every
weight-independent definition (`verts`, `deg`, `IsTransversal`, `IsClosed`, the gadgets `H₁₀`, …)
and every gadget fact proved by `decide` is reused from `Lab.HenningYeo` (namespace
`OpenProblemsLab.HY`); only the weight-dependent part of the argument is redone here.
-/

namespace OpenProblemsLab.HYW

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α]

/-- The weight `w(H) = 8 n + 7 m + 1 h`. -/
def wt (E : Finset (Finset α)) : ℕ := 8 * (verts E).card + 7 * E.card + 1 * hE E

end OpenProblemsLab.HYW
