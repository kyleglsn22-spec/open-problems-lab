import Mathlib

/-!
# Erdős #840, counting lemmas

Two finite facts used in the autoconvolution bound for quasi-Sidon sets (`Lab.Erdos840.Bridge`).

* `sum_le_image_add`: if `φ ≤ H`, summing `φ ∘ σ` over a finite set `P` costs at most the sum
  of `φ` over the image of `σ`, plus `H` for every element lost by `σ` (`|P| - |σ(P)|`).
* `card_pairs_le`: the number of pairs `(a, b) ∈ A × A` with `a ≤ b` is at most `(k² + k)/2`.
-/

open Finset

namespace Erdos840Lab

/-- Summing `φ ∘ σ` over `P` costs at most the sum over the image, plus `H` per lost element. -/
theorem sum_le_image_add {ι κ : Type*} [DecidableEq κ] (P : Finset ι) (σ : ι → κ) (φ : κ → ℝ)
    (H : ℝ) (hφH : ∀ s, φ s ≤ H) :
    ∑ p ∈ P, φ (σ p) ≤ ∑ s ∈ P.image σ, φ s + H * ((P.card : ℝ) - (P.image σ).card) := by
  classical
  -- regroup the sum by fibres of `σ`
  have hfib : ∑ p ∈ P, φ (σ p) = ∑ s ∈ P.image σ, ((P.filter (fun p => σ p = s)).card : ℝ) * φ s := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := P) (t := P.image σ) (g := σ)
      (fun p hp => Finset.mem_image_of_mem σ hp)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => φ s) (fun p hp => by rw [(Finset.mem_filter.1 hp).2]),
      Finset.sum_const, nsmul_eq_mul]
  have hcard : ∑ s ∈ P.image σ, ((P.filter (fun p => σ p = s)).card : ℝ) = P.card := by
    have := Finset.card_eq_sum_card_fiberwise (s := P) (t := P.image σ) (f := σ)
      (fun p hp => Finset.mem_image_of_mem σ hp)
    exact_mod_cast this.symm
  rw [hfib]
  have key : ∀ s ∈ P.image σ, ((P.filter (fun p => σ p = s)).card : ℝ) * φ s ≤
      φ s + H * (((P.filter (fun p => σ p = s)).card : ℝ) - 1) := by
    intro s hs
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hs
    have h1 : (1 : ℝ) ≤ (P.filter (fun q => σ q = σ p)).card := by
      have h0 : 0 < (P.filter (fun q => σ q = σ p)).card :=
        Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨hp, rfl⟩⟩
      exact_mod_cast h0
    nlinarith [hφH (σ p)]
  calc ∑ s ∈ P.image σ, ((P.filter (fun p => σ p = s)).card : ℝ) * φ s
      ≤ ∑ s ∈ P.image σ, (φ s + H * (((P.filter (fun p => σ p = s)).card : ℝ) - 1)) :=
        Finset.sum_le_sum key
    _ = ∑ s ∈ P.image σ, φ s + H * ((P.card : ℝ) - (P.image σ).card) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hcard]
        simp

/-- The pairs `(a, b) ∈ A × A` with `a ≤ b`. -/
def pairs (A : Finset ℕ) : Finset (ℕ × ℕ) := (A ×ˢ A).filter (fun p => p.1 ≤ p.2)

theorem card_pairs_le (A : Finset ℕ) : 2 * (pairs A).card ≤ A.card ^ 2 + A.card := by
  classical
  set P := pairs A
  set Q := P.image Prod.swap
  have hQ : Q.card = P.card := Finset.card_image_of_injective _ Prod.swap_injective
  have hU : P ∪ Q ⊆ A ×ˢ A := by
    intro p hp
    rcases Finset.mem_union.1 hp with h | h
    · exact (Finset.mem_filter.1 h).1
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h
      have := (Finset.mem_filter.1 hq).1
      simp only [Finset.mem_product] at this ⊢
      exact ⟨this.2, this.1⟩
  have hI : P ∩ Q ⊆ A.image (fun a => (a, a)) := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h2
    have hq' := Finset.mem_filter.1 hq
    have h1' := (Finset.mem_filter.1 h1).2
    simp only [Prod.fst_swap, Prod.snd_swap] at h1'
    have : q.1 = q.2 := le_antisymm hq'.2 h1'
    refine Finset.mem_image.2 ⟨q.1, (Finset.mem_product.1 hq'.1).1, ?_⟩
    ext <;> simp [this]
  have h := Finset.card_union_add_card_inter P Q
  have hu := Finset.card_le_card hU
  have hi := (Finset.card_le_card hI).trans Finset.card_image_le
  rw [Finset.card_product] at hu
  nlinarith

end Erdos840Lab
