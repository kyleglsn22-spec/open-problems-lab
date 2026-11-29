import Lab.HenningYeo.Claim44

/-!
# Henning–Yeo with weights `4009/3990/983`: the weight

The reweighted version of `Lab.HenningYeo` (namespace `OpenProblemsLab.HYK`). Every
weight-independent definition (`verts`, `deg`, `IsTransversal`, `IsClosed`, the gadgets `H₁₀`, …)
and every gadget fact proved by `decide` is reused from `Lab.HenningYeo` (namespace
`OpenProblemsLab.HY`); only the weight-dependent part of the argument is redone here.
-/

namespace OpenProblemsLab.HYK

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α]

/-- The weight `w(H) = 4009 n + 3990 m + 983 h` (all scaled by `1000`). -/
def wt (E : Finset (Finset α)) : ℕ := 4009 * (verts E).card + 3990 * E.card + 983 * hE E

end OpenProblemsLab.HYK
