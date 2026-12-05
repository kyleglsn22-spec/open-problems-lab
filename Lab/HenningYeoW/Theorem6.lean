import Lab.HenningYeoW.Claim10
import Lab.HenningYeoW.Pendant
import Lab.HenningYeoW.Theorem7

/-!
# Henning–Yeo Theorem 6 with weights `8/7/1`, for class `K`

The final contradiction: by Claim 10 a minimal counterexample is 3-regular, which class `K`
forbids. (Henning–Yeo's Claims 11–15 handle 3-regular graphs; class `K` makes them
unnecessary.) Hence `32 τ ≤ 8 n + 7 m + 1 h` for every linear 3-uniform `F₇`-free
hypergraph with no nonempty 3-regular sub-hypergraph (`theorem6K`).
-/

namespace OpenProblemsLab.HYW

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α]

namespace MinCex

variable {E : Finset (Finset α)}

/-- A minimal counterexample does not exist. -/
lemma false (h : MinCex E) : False := by
  -- class `K`: by Claim 10 a minimal counterexample is 3-regular, which `K` forbids
  obtain ⟨v, hv, hne⟩ := h.K E subset_rfl h.nonempty
  exact hne (h.claim10 v hv)

end MinCex

/-- Every linear 3-uniform `F₇`-free hypergraph in class `K` satisfies `Goal6`. -/
theorem goal6_all : ∀ E : Finset (Finset α), IsL3 E → F7Free E → No3Reg E → Goal6 E := by
  intro E
  induction hn : sz E using Nat.strong_induction_on generalizing E with
  | _ n ih =>
    intro hL hF hK
    by_contra hbad
    exact MinCex.false ⟨hL, hF, hK, fun E' hlt hL' hF' hK' => ih (sz E') (hn ▸ hlt) E' rfl hL' hF' hK',
      hbad⟩

/-- **Henning–Yeo Theorem 6, reweighted, class `K`**: `32 τ(H) ≤ 8 n + 7 m + 1 h` for
every linear 3-uniform hypergraph `H` without a copy of `F₇` and with no nonempty 3-regular
sub-hypergraph. -/
theorem theorem6K : ∀ E : Finset (Finset α), IsL3 E → F7Free E → No3Reg E →
    ∃ T : Finset α, IsTransversal E T ∧ 32 * T.card ≤ wt E :=
  fun E hL hF hK => (goal6_all E hL hF hK).1

end OpenProblemsLab.HYW
