import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Lattice
import Mathlib.Tactic.Linarith

/-!
# A Nordhaus–Gaddum conjecture for the Cheeger constant: counterexamples

M. Kempton, S. Muthuprakash and X. Zaitzeff, *Nordhaus–Gaddum upper bounds for graph connectivity
parameters*, arXiv:2606.12751v1, §4.1, Conjecture 1: if `G ≠ S_n` (the star), then
`max{h(G), h(Gᶜ)} ≤ h(K₃ ∨ E_{n-3})`, where the Cheeger constant is
`h(G) = min_{∅ ≠ X ⊊ V} |∂(X, X̄)| / min{vol(X), vol(X̄)}`.

K. Özdemir (zenodo 10.5281/zenodo.23685915, Oct 2026) observes that the complete graph violates
this: `h(K₅) = 3/4 > 5/7 = h(K₃ ∨ E₂)`, `h(K₇) = 2/3 > 3/5 = h(K₃ ∨ E₄)`,
`h(K₉) = 5/8 > 3/5 = h(K₃ ∨ E₆)`. We check these three cases from the definition.

Conventions: rational division with `x / 0 = 0` (only `0 / 0` can occur, since the cut is at most
each volume; it arises for edgeless pieces, matching the paper's convention `h = 0` for disconnected
graphs). The minimum is over all nonempty proper vertex subsets.
-/

namespace OpenProblemsLab.CheegerNG

open Finset

variable {n : ℕ}

/-- Edges between `X` and its complement (counted once, as ordered pairs `(x, y)`, `x ∈ X`). -/
def cut (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (X : Finset (Fin n)) : ℕ :=
  ((X ×ˢ Xᶜ).filter fun p => G.Adj p.1 p.2).card

/-- `vol X = ∑_{v ∈ X} deg v`. -/
def vol (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (X : Finset (Fin n)) : ℕ :=
  ∑ v ∈ X, G.degree v

/-- The Cheeger ratio of a vertex set. -/
def ratio (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (X : Finset (Fin n)) : ℚ :=
  (cut G X : ℚ) / (min (vol G X) (vol G Xᶜ) : ℕ)

/-- Nonempty proper vertex subsets. -/
def proper (n : ℕ) : Finset (Finset (Fin n)) :=
  (univ : Finset (Fin n)).powerset.filter fun X => X.Nonempty ∧ X ≠ univ

/-- The Cheeger constant (`0` if there is no nonempty proper subset, i.e. `n ≤ 1`). -/
def cheeger (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℚ :=
  if h : (proper n).Nonempty then (proper n).inf' h (ratio G) else 0

/-- `G` is a star `S_n`: some centre `c` is adjacent to all other vertices and there are no other
edges. -/
def IsStar (G : SimpleGraph (Fin n)) : Prop :=
  ∃ c, ∀ u v, G.Adj u v ↔ u ≠ v ∧ (u = c ∨ v = c)

/-- The generalized star `K₃ ∨ E_{n-3}` on `Fin n`: vertices `0, 1, 2` are adjacent to everything,
the others only to `0, 1, 2`. -/
def K3E (n : ℕ) : SimpleGraph (Fin n) := SimpleGraph.fromRel fun u _ => u.val < 3

instance (n : ℕ) : DecidableRel (K3E n).Adj := fun u v => by unfold K3E; infer_instance

/-- Kempton–Muthuprakash–Zaitzeff, Conjecture 1 (for `n ≥ 4`). The paper excludes `G = S_n`; we
also exclude `Gᶜ = S_n` (as the symmetric form intends, since `h(S_n) = 1`), which makes the
statement weaker and the refutation stronger. -/
def KZMConjecture : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], ¬ IsStar G → ¬ IsStar Gᶜ →
    max (cheeger G) (cheeger Gᶜ) ≤ cheeger (K3E n)

theorem cheeger_le {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {X : Finset (Fin n)}
    (hX : X ∈ proper n) : cheeger G ≤ ratio G X := by
  have h : (proper n).Nonempty := ⟨X, hX⟩
  rw [cheeger, dif_pos h]
  exact inf'_le _ hX

theorem le_cheeger {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {q : ℚ}
    (hne : (proper n).Nonempty) (h : ∀ X ∈ proper n, q ≤ ratio G X) : q ≤ cheeger G := by
  rw [cheeger, dif_pos hne]
  exact le_inf' _ _ h

/-- A refutation from three finite facts about one `n`. -/
theorem refute (m : ℕ) (hm : 4 ≤ m) (q : ℚ) (X : Finset (Fin m)) (hX : X ∈ proper m)
    (hne : (proper m).Nonempty)
    (hK : ∀ Y ∈ proper m, q ≤ ratio (⊤ : SimpleGraph (Fin m)) Y)
    (hE : ratio (K3E m) X < q)
    (hstar : ¬ IsStar (⊤ : SimpleGraph (Fin m)))
    (hstar' : ¬ IsStar (⊤ : SimpleGraph (Fin m))ᶜ) : ¬ KZMConjecture := by
  intro h
  have h1 := h m hm ⊤ hstar hstar'
  have h2 : q ≤ cheeger (⊤ : SimpleGraph (Fin m)) := le_cheeger hne hK
  have h3 : cheeger (K3E m) ≤ ratio (K3E m) X := cheeger_le hX
  have := le_max_left (cheeger (⊤ : SimpleGraph (Fin m))) (cheeger (⊤ : SimpleGraph (Fin m))ᶜ)
  linarith

theorem not_star_top (m : ℕ) (hm : 3 ≤ m) : ¬ IsStar (⊤ : SimpleGraph (Fin m)) := by
  rintro ⟨c, hc⟩
  -- pick two distinct vertices different from `c`
  obtain ⟨u, v, huv, huc, hvc⟩ : ∃ u v : Fin m, u ≠ v ∧ u ≠ c ∧ v ≠ c := by
    have h3 : 2 ≤ (univ.erase c).card := by
      rw [card_erase_of_mem (mem_univ c), card_univ, Fintype.card_fin]
      omega
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (lt_of_lt_of_le (by norm_num) h3)
    exact ⟨u, v, huv, ne_of_mem_erase hu, ne_of_mem_erase hv⟩
  have := (hc u v).mp ((SimpleGraph.top_adj u v).mpr huv)
  rcases this.2 with h | h
  · exact huc h
  · exact hvc h

/-- The complement of `K_m` is edgeless, so it is not a star once `m ≥ 2`. -/
theorem not_star_compl_top (m : ℕ) (hm : 2 ≤ m) : ¬ IsStar (⊤ : SimpleGraph (Fin m))ᶜ := by
  rintro ⟨c, hc⟩
  obtain ⟨u, hu⟩ : ∃ u : Fin m, u ≠ c := by
    by_contra hne
    push Not at hne
    have h1 := hne ⟨0, by omega⟩
    have h2 := hne ⟨1, by omega⟩
    have := h1.trans h2.symm
    simp [Fin.ext_iff] at this
  have := (hc u c).mpr ⟨hu, Or.inr rfl⟩
  simp at this

/-- `n = 5`: `h(K₅) = 3/4 > 5/7 = h(K₃ ∨ E₂)` (witness `X = {0, 3}` for the right side). -/
theorem not_KZMConjecture : ¬ KZMConjecture :=
  refute 5 (by decide) (3/4) {0, 3} (by decide +kernel) ⟨{0}, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (not_star_top 5 (by decide))
    (not_star_compl_top 5 (by decide))

/-- `n = 7`: `h(K₇) = 2/3 > 3/5 ≥ h(K₃ ∨ E₄)`. -/
theorem not_KZMConjecture_7 : ¬ KZMConjecture :=
  refute 7 (by decide) (2/3) {0, 1, 3} (by decide +kernel) ⟨{0}, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (not_star_top 7 (by decide))
    (not_star_compl_top 7 (by decide))

/-- `n = 9`: `h(K₉) = 5/8 > 3/5 ≥ h(K₃ ∨ E₆)`. -/
theorem not_KZMConjecture_9 : ¬ KZMConjecture :=
  refute 9 (by decide) (5/8) {0, 1, 3, 4} (by decide +kernel) ⟨{0}, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (not_star_top 9 (by decide))
    (not_star_compl_top 9 (by decide))

end OpenProblemsLab.CheegerNG
