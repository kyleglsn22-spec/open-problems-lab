import Lab.Erdos757.EightN
import Lab.Erdos757.FiveNinths

/-!
# Erdős #757: Conjecture A and what it would give

`explorer/erdos757/IDEAS.md`, Card 1. **Conjecture A**: every hypergraph in the class `C`
satisfies `9τ ≤ 3n + m`. Here `C` is the class of 3-uniform hypergraphs that are

* linear (two edges share at most one vertex),
* `F₇`-free (no copy of the affine plane `AG(2,3)` minus two points),
* sparse: every vertex set `S` with `|S| ≥ 2` contains at most `|S| − 2` edges.

This file is scaffolding, not a proof of Conjecture A:

* `ConjectureA` is stated as a `Prop` (it is **open**);
* `apEdges_inC`: the progression hypergraph of every `(4,5)`-set of reals is in `C`;
* `sSup_eq_five_ninths_of_conjectureA`: Conjecture A implies `c = 5/9` exactly, using our
  Lean upper bound `c ≤ 5/9` (`FiveNinths.sSup_le_five_ninths`).

So the day Conjecture A is proved, the final step to `c = 5/9` is already checked.
-/

namespace OpenProblemsLab.E757.ConjA

open OpenProblemsLab.HY OpenProblemsLab.E757.LowerBound OpenProblemsLab.E757.EightN

variable {α : Type*} [DecidableEq α]

/-- Every vertex set `S` with `|S| ≥ 2` contains at most `|S| − 2` edges. -/
def Sparse (E : Finset (Finset α)) : Prop :=
  ∀ S : Finset α, 2 ≤ S.card → (E.filter (· ⊆ S)).card + 2 ≤ S.card

/-- The class `C`: linear 3-uniform, `F₇`-free and sparse. -/
structure InC (E : Finset (Finset α)) : Prop where
  l3 : IsL3 E
  f7 : HY.F7Free E
  sparse : Sparse E

/-- **Conjecture A** (open): every `H ∈ C` has a transversal `T` with
`9|T| ≤ 3n + m`, where `n` is the number of vertices of `H` and `m` the number of edges. -/
def ConjectureA : Prop :=
  ∀ (β : Type) [DecidableEq β] (E : Finset (Finset β)), InC E →
    ∃ T : Finset β, IsTransversal E T ∧ 9 * T.card ≤ 3 * (verts E).card + E.card

/-- The progression hypergraph of a `(4,5)`-set is sparse. -/
lemma apEdges_sparse {F : Finset ℝ} (h : Is45 (F : Set ℝ)) : Sparse (apEdges F) := by
  intro S hS
  set ES := (apEdges F).filter (· ⊆ S)
  rcases ES.eq_empty_or_nonempty with he | hne
  · rw [he]; simpa using hS
  · have h1 : ES.card + 2 ≤ (verts ES).card := card_add_two_le h (Finset.filter_subset _ _) hne
    have h2 : verts ES ⊆ S := by
      intro x hx
      obtain ⟨_, he, hxe⟩ := mem_verts.1 hx
      exact (Finset.mem_filter.1 he).2 hxe
    have := Finset.card_le_card h2
    omega

/-- The progression hypergraph of every `(4,5)`-set of reals lies in `C`. -/
theorem apEdges_inC {F : Finset ℝ} (h : Is45 (F : Set ℝ)) : InC (apEdges F) :=
  ⟨⟨fun _ he => (apEdges_spec he).2, apEdges_linear h⟩, apEdges_F7Free h, apEdges_sparse h⟩

/-- Conjecture A gives every `(4,5)`-set a Sidon subset with at least `5n/9` points. -/
theorem exists_sidon_of_conjectureA (hA : ConjectureA) {F : Finset ℝ} (h : Is45 (F : Set ℝ)) :
    ∃ S ⊆ F, IsSidon (S : Set ℝ) ∧ 5 * F.card ≤ 9 * S.card := by
  set E := apEdges F
  obtain ⟨T, hT, hTw⟩ := hA ℝ E (apEdges_inC h)
  have hEV : verts E ⊆ F := by
    intro x hx
    obtain ⟨e, he, hxe⟩ := mem_verts.1 hx
    exact (apEdges_spec he).1 hxe
  set T' := T ∩ verts E
  have hT' : IsTransversal E T' := hT.inter_verts
  have hT'F : T' ⊆ F := Finset.inter_subset_right.trans hEV
  have hT'c : T'.card ≤ T.card := Finset.card_le_card Finset.inter_subset_left
  have hVF := Finset.card_le_card hEV
  -- `m ≤ n − 2` when there is a progression, `m = 0` otherwise
  have hm : E.card ≤ (verts E).card := by
    rcases E.eq_empty_or_nonempty with he | hne
    · rw [he]; simp
    · have := card_add_two_le h (Finset.Subset.refl E) hne; omega
  refine ⟨F \ T', Finset.sdiff_subset, ?_, ?_⟩
  · apply isSidon_of_free h Finset.sdiff_subset
    intro x hx y hy z hz hxy hyz hs
    obtain ⟨w, hw⟩ := hT' {x, y, z} (mem_apEdges.2 ⟨x, y, z, Finset.sdiff_subset hx,
      Finset.sdiff_subset hy, Finset.sdiff_subset hz, hxy, hyz, hs, rfl⟩)
    obtain ⟨hw1, hw2⟩ := Finset.mem_inter.1 hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw1
    rcases hw1 with rfl | rfl | rfl
    · exact (Finset.mem_sdiff.1 hx).2 hw2
    · exact (Finset.mem_sdiff.1 hy).2 hw2
    · exact (Finset.mem_sdiff.1 hz).2 hw2
  · rw [Finset.card_sdiff_of_subset hT'F]
    have := Finset.card_le_card hT'F
    omega

/-- Conjecture A implies that `5/9` is admissible. -/
theorem isAdmissible_five_ninths_of_conjectureA (hA : ConjectureA) :
    Erdos757.IsAdmissible (5 / 9) := by
  intro A hAf h45
  obtain ⟨F, rfl⟩ : ∃ F : Finset ℝ, (F : Set ℝ) = A := ⟨hAf.toFinset, hAf.coe_toFinset⟩
  obtain ⟨S, hSF, hSid, hS⟩ := exists_sidon_of_conjectureA hA (F := F) h45
  refine ⟨(S : Set ℝ), Finset.coe_subset.2 hSF, hSid, ?_⟩
  rw [Set.ncard_coe_finset, Set.ncard_coe_finset]
  have : ((5 * F.card : ℕ) : ℝ) ≤ ((9 * S.card : ℕ) : ℝ) := by exact_mod_cast hS
  push_cast at this
  linarith

/-- **Conjecture A ⇒ `c = 5/9` exactly** for Erdős #757. -/
theorem sSup_eq_five_ninths_of_conjectureA (hA : ConjectureA) :
    sSup {c : ℝ | Erdos757.IsAdmissible c} = 5 / 9 :=
  le_antisymm FiveNinths.sSup_le_five_ninths
    (le_csSup ⟨4 / 7, fun _ hc => FourSevenths.admissible_le hc⟩
      (isAdmissible_five_ninths_of_conjectureA hA))

end OpenProblemsLab.E757.ConjA
