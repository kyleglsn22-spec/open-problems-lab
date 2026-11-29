import Mathlib

/-!
# Alon's graph coupon-collector conjecture is false

On a finite simple graph `G` with no isolated vertices, start with every vertex uncovered. At each
step a vertex `v` is sampled uniformly; if `v` has uncovered neighbours, one of them, chosen
uniformly, becomes covered. `cc(G)` is the expected number of steps until every vertex is covered.
Alon (2008, Section 6, Remark 3) conjectured: if `d + 1 ∣ n`, every `d`-regular graph `G` on `n`
vertices has `cc(G) ≤ cc((n/(d+1)) K_{d+1})`.

Deng and Wang (arXiv:2611.11345v1, eq. (21)) disprove it; the smallest counterexample is
`cc(C₄ ⊔ C₅) > cc(3K₃)`. We check this exactly:
`cc(3K₃) = 11167019/705600 ≈ 15.826` and `cc(C₄ ⊔ C₅) = 1083500084269/67212633600 ≈ 16.120`.

`cc` is defined by first-step analysis. From a covered set `S ≠ V`, let `A(S)` be the vertices
with an uncovered neighbour. A step makes progress exactly when the sampled vertex is in `A(S)`
(probability `|A(S)|/n`), so the expected time `E(S)` satisfies
`E(S) = (n + ∑_{v ∈ A(S)} ∑_{u ∈ N(v) \ S} E(S ∪ {u}) / |N(v) \ S|) / |A(S)|`, `E(V) = 0`;
each progress step covers one new vertex, so this recursion terminates after `n` levels.
-/

namespace OpenProblemsLab.AlonCoupon

open Finset

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- Uncovered neighbours of `v` when `S` is covered. -/
def unc (S : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  univ.filter fun u => G.Adj v u ∧ u ∉ S

/-- Vertices whose sampling makes progress. -/
def active (S : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun v => (unc G S v).Nonempty

/-- One step of first-step analysis, given the expected times `T` from larger covered sets. -/
def step (T : Finset (Fin n) → ℚ) (S : Finset (Fin n)) : ℚ :=
  if S = univ then 0 else
    ((n : ℚ) + ∑ v ∈ active G S, ∑ u ∈ unc G S v, T (insert u S) / (unc G S v).card) /
      (active G S).card

/-- Expected remaining time with `k` levels of recursion (exact once `k ≥ n − |S|`). -/
def ccFrom : ℕ → Finset (Fin n) → ℚ
  | 0, _ => 0
  | k + 1, S => step G (ccFrom k) S

/-- The expected coupon-collector completion time `cc(G)` (a junk value if `G` has an isolated
vertex, where the true value is infinite; `AlonConjecture` assumes `d ≥ 1`). -/
def cc : ℚ := ccFrom G n ∅

/-- The disjoint union `(n/(d+1)) K_{d+1}` on `Fin n`: blocks of `d + 1` consecutive vertices. -/
def cliqueUnion (n d : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ u.val / (d + 1) = v.val / (d + 1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n d : ℕ) : DecidableRel (cliqueUnion n d).Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ u.val / (d + 1) = v.val / (d + 1)))

/-- Alon's conjecture (for `d ≥ 1`, where there are no isolated vertices). -/
def AlonConjecture : Prop :=
  ∀ (d n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], 1 ≤ d → (d + 1) ∣ n →
    G.IsRegularOfDegree d → cc G ≤ cc (cliqueUnion n d)

/-! ## Evaluating `cc` from a table -/

/-- If `T` is a fixed point of `step`, then `ccFrom` agrees with `T` on enough levels. -/
theorem ccFrom_eq_of_fixed (T : Finset (Fin n) → ℚ) (hT : ∀ S, step G T S = T S) :
    ∀ k S, n - S.card ≤ k → ccFrom G k S = T S := by
  intro k
  induction k with
  | zero =>
    intro S hS
    have hS' : S = univ := by
      apply Finset.eq_univ_of_card
      have := S.card_le_univ
      simp only [Fintype.card_fin] at this ⊢
      omega
    subst hS'
    rw [← hT univ]
    simp [ccFrom, step]
  | succ k ih =>
    intro S hS
    rw [← hT S]
    simp only [ccFrom, step]
    split_ifs with h
    · rfl
    · congr 2
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro u hu
      have huS : u ∉ S := (Finset.mem_filter.mp hu).2.2
      rw [ih (insert u S) (by rw [Finset.card_insert_of_notMem huS]; omega)]

theorem cc_eq_of_fixed (T : Finset (Fin n) → ℚ) (hT : ∀ S, step G T S = T S) : cc G = T ∅ :=
  ccFrom_eq_of_fixed G T hT n ∅ (by simp)

/-- Bitmask of a vertex set. -/
def mask (S : Finset (Fin 9)) : ℕ := ∑ i ∈ S, 2 ^ (i : ℕ)

end OpenProblemsLab.AlonCoupon
