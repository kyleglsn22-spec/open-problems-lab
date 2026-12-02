import Lab.HenningYeo.Basic

/-!
# Erdős #757: Lemma 14 (edge drop), two forced points on one edge cost slack 7

Paper source: `explorer/erdos757/aprime/README.md`, Lemma 14 (757-21, audited), with the
definitions from the top of that README and from Theorem 7 ("forced"). Proof-task issue #4015.

This file is **abstract**, as the issue asks: the class `Q` (Q8-free members of class C in the
README) is modelled by an arbitrary predicate on finite hypergraphs that is closed under deleting
an edge, and Lemma 9 of the README is taken as a **hypothesis** (`Lemma9Hyp`), not proved here.

## Definitions and how they map to the README

* A hypergraph is a pair `(V, E)`: a finite point set `V : Finset α` and an edge set
  `E : Finset (Finset α)`. README: "`H` is a 3-uniform hypergraph with `n` vertices and `m`
  edges". We keep `V` explicit (rather than using `HY.verts E`) because the README's `M − g`
  deletes an edge and keeps every point, so `n(M − g) = n(M)`; with `verts E` an endpoint of
  `g` could disappear. `IsHypergraph V E` says every edge lies in `V`, and `E` is linear and
  3-uniform (`HY.IsL3`: "linear" in the README's class C).
* `tau E` is the transversal number `τ`: the least size of a set meeting every edge
  (`HY.IsTransversal`). It is defined with `sInf`, which is the true minimum whenever a
  transversal exists (always the case for a hypergraph, `V` itself being one).
* `slack V E = 3n + m − 9τ` as an integer. README: "the **slack** is `s(H) = W(H) − 9τ(H)`,
  `W(H) = 3n + m`".
* `IsMinTransversal E T`: `T` is a transversal with `|T| = τ`.
* `Forced E c`: no minimum transversal contains `c`. README (Theorem 7): "A vertex of `M` is
  **forced** if it lies in every maximum independent set (largest Sidon subset) of `M`, that is,
  in no minimum transversal."
* `EdgeDeletionClosed Q`: `Q V E` and `g ∈ E` give `Q V (E − g)`. README (Lemma 14's proof):
  "every condition defining Q survives deleting an edge."
* `Lemma9Hyp Q N`: the conclusion of the README's Lemma 9, for every member of `Q` with at most
  `N` points: "if `c ≠ d` are forced in `M` and lie in no common edge of `M`, then `s(M) ≥ 6`."
  Lemma 9 itself assumes T\* for members of Q with at most `n(M) + 1` points; here we simply
  assume its conclusion for members with at most `n(M) + 1` points (the issue's form). The proof
  below only uses it at `M − g`, which has exactly `n(M)` points.

## Main result

* `edge_drop` (**Lemma 14**): if `M = (V, E)` is in `Q`, `Q` is closed under deleting an edge,
  Lemma 9's conclusion holds for members of `Q` with at most `n(M) + 1` points, and `c ≠ d` are
  forced in `M` and lie in a common edge `g`, then `s(M) ≥ 7`.

The proof follows the README line by line (`M⁻ = M − g`):
1. `tau_erase_eq`: `τ(M⁻) = τ(M)`;
2. `forced_erase`: `c` and `d` stay forced in `M⁻`;
3. by linearity, `c` and `d` share no edge of `M⁻`;
4. Lemma 9 gives `s(M⁻) ≥ 6`, and `s(M) = s(M⁻) + 1`.
-/

namespace OpenProblemsLab.E757.EdgeDrop

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α]

/-! ### Definitions -/

/-- A finite hypergraph `(V, E)` of the README: every edge lies in the point set `V`, and the
edges are 3-element sets, any two meeting in at most one point (linear, 3-uniform). -/
structure IsHypergraph (V : Finset α) (E : Finset (Finset α)) : Prop where
  subset : ∀ e ∈ E, e ⊆ V
  l3 : IsL3 E

/-- The transversal number `τ(E)`: the least size of a set meeting every edge. -/
noncomputable def tau (E : Finset (Finset α)) : ℕ :=
  sInf {k | ∃ T : Finset α, IsTransversal E T ∧ T.card = k}

/-- The slack `s = 3n + m − 9τ` (README: `s(H) = W(H) − 9τ(H)` with `W(H) = 3n + m`). -/
noncomputable def slack (V : Finset α) (E : Finset (Finset α)) : ℤ :=
  3 * (V.card : ℤ) + (E.card : ℤ) - 9 * (tau E : ℤ)

/-- `T` is a minimum transversal. -/
def IsMinTransversal (E : Finset (Finset α)) (T : Finset α) : Prop :=
  IsTransversal E T ∧ T.card = tau E

/-- README, Theorem 7: a point is **forced** if it lies in no minimum transversal. -/
def Forced (E : Finset (Finset α)) (c : α) : Prop :=
  ∀ T : Finset α, IsMinTransversal E T → c ∉ T

/-- The class `Q` is closed under deleting an edge (points are kept). -/
def EdgeDeletionClosed (Q : Finset α → Finset (Finset α) → Prop) : Prop :=
  ∀ (V : Finset α) (E : Finset (Finset α)) (g : Finset α), Q V E → g ∈ E → Q V (E.erase g)

/-- The conclusion of the README's **Lemma 9**, for every member of `Q` with at most `N` points:
two distinct forced points that lie in no common edge give slack at least `6`.
(Taken as a hypothesis; Lemma 9 is out of scope for this file.) -/
def Lemma9Hyp (Q : Finset α → Finset (Finset α) → Prop) (N : ℕ) : Prop :=
  ∀ (V : Finset α) (E : Finset (Finset α)), Q V E → IsHypergraph V E → V.card ≤ N →
    ∀ c d : α, c ∈ V → d ∈ V → c ≠ d → Forced E c → Forced E d →
      (∀ e ∈ E, ¬ (c ∈ e ∧ d ∈ e)) → 6 ≤ slack V E

/-! ### Basic facts about `τ` -/

/-- Every transversal has at least `τ` points. -/
lemma tau_le_card {E : Finset (Finset α)} {T : Finset α} (hT : IsTransversal E T) :
    tau E ≤ T.card :=
  Nat.sInf_le ⟨T, hT, rfl⟩

/-- If some transversal exists, a minimum one exists. -/
lemma exists_isMinTransversal {E : Finset (Finset α)} {T₀ : Finset α}
    (hT₀ : IsTransversal E T₀) : ∃ T, IsMinTransversal E T :=
  Nat.sInf_mem (s := {k | ∃ T : Finset α, IsTransversal E T ∧ T.card = k}) ⟨_, T₀, hT₀, rfl⟩

/-- The point set of a hypergraph is a transversal (edges are nonempty and lie in `V`). -/
lemma IsHypergraph.isTransversal_univ {V : Finset α} {E : Finset (Finset α)}
    (hH : IsHypergraph V E) : IsTransversal E V := by
  intro e he
  have hne : e.Nonempty := by
    rw [← Finset.card_pos, hH.l3.card3 e he]; norm_num
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, Finset.mem_inter.2 ⟨hx, hH.subset e he hx⟩⟩

lemma IsHypergraph.erase {V : Finset α} {E : Finset (Finset α)} (hH : IsHypergraph V E)
    (g : Finset α) : IsHypergraph V (E.erase g) :=
  ⟨fun e he => hH.subset e (Finset.mem_of_mem_erase he),
    hH.l3.mono (Finset.erase_subset g E)⟩

/-- A transversal of `M − g` that meets `g` is a transversal of `M`. -/
lemma isTransversal_of_erase {E : Finset (Finset α)} {g T : Finset α}
    (hT : IsTransversal (E.erase g) T) (hg : (g ∩ T).Nonempty) : IsTransversal E T := by
  intro e he
  by_cases heg : e = g
  · exact heg ▸ hg
  · exact hT e (Finset.mem_erase.2 ⟨heg, he⟩)

/-! ### The three steps of the README's proof -/

/-- Step 1: `τ(M − g) = τ(M)` when `g` contains a forced point `c`. -/
lemma tau_erase_eq {V : Finset α} {E : Finset (Finset α)} (hH : IsHypergraph V E)
    {g : Finset α} {c : α} (hcg : c ∈ g) (hc : Forced E c) :
    tau (E.erase g) = tau E := by
  -- `τ(M − g) ≤ τ(M)`: a minimum transversal of `M` covers `M − g`.
  obtain ⟨T₀, hT₀, hT₀c⟩ := exists_isMinTransversal hH.isTransversal_univ
  have hle : tau (E.erase g) ≤ tau E :=
    hT₀c ▸ tau_le_card (hT₀.mono (Finset.erase_subset g E))
  -- `τ(M) ≤ τ(M − g)`: take a minimum transversal `T` of `M − g`.
  obtain ⟨T, hT, hTc⟩ := exists_isMinTransversal (hH.erase g).isTransversal_univ
  by_cases hTg : (g ∩ T).Nonempty
  · -- It meets `g`, so it covers `M`.
    have := tau_le_card (isTransversal_of_erase hT hTg)
    omega
  · -- It misses `g`. If `τ(M − g) < τ(M)`, then `T + c` is a minimum transversal of `M`
    -- through `c`, against forcedness.
    by_contra hne
    have hlt : tau (E.erase g) < tau E := lt_of_le_of_ne hle hne
    have hTc' : IsTransversal E (insert c T) := by
      refine isTransversal_of_erase (g := g) (fun e he => ?_)
        ⟨c, Finset.mem_inter.2 ⟨hcg, Finset.mem_insert_self c T⟩⟩
      obtain ⟨y, hy⟩ := hT e he
      exact ⟨y, Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hy).1,
        Finset.mem_insert_of_mem (Finset.mem_inter.1 hy).2⟩⟩
    have h1 := tau_le_card hTc'
    have h2 := Finset.card_insert_le c T
    exact hc (insert c T) ⟨hTc', by omega⟩ (Finset.mem_insert_self c T)

/-- Step 2: a forced point `c` of `M` on the edge `g` stays forced in `M − g`, provided `g`
contains some forced point `c₀` (used for `τ(M − g) = τ(M)`). Lemma 14 applies it twice, with
`c₀ = c` for both `c` and `d`. -/
lemma forced_erase {V : Finset α} {E : Finset (Finset α)} (hH : IsHypergraph V E)
    {g : Finset α} {c₀ c : α} (hc₀g : c₀ ∈ g) (hc₀ : Forced E c₀) (hcg : c ∈ g)
    (hc : Forced E c) : Forced (E.erase g) c := by
  intro T ⟨hT, hTc⟩ hcT
  -- A minimum transversal of `M − g` through `c` meets `g`, so it covers `M` with `τ(M)` points.
  have hcov : IsTransversal E T :=
    isTransversal_of_erase hT ⟨c, Finset.mem_inter.2 ⟨hcg, hcT⟩⟩
  have hτ := tau_erase_eq hH hc₀g hc₀
  exact hc T ⟨hcov, hTc.trans hτ⟩ hcT

/-- Step 3 (linearity): `c ≠ d` in a common edge `g` share no other edge. -/
lemma no_common_edge_erase {V : Finset α} {E : Finset (Finset α)} (hH : IsHypergraph V E)
    {g : Finset α} (hg : g ∈ E) {c d : α} (hcd : c ≠ d) (hcg : c ∈ g) (hdg : d ∈ g) :
    ∀ e ∈ E.erase g, ¬ (c ∈ e ∧ d ∈ e) := by
  intro e he ⟨hce, hde⟩
  obtain ⟨heg, heE⟩ := Finset.mem_erase.1 he
  have h1 := hH.l3.linear e heE g hg heg
  have hsub : ({c, d} : Finset α) ⊆ e ∩ g := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_inter.2 ⟨hce, hcg⟩
    · exact Finset.mem_inter.2 ⟨hde, hdg⟩
  have h2 := Finset.card_le_card hsub
  rw [Finset.card_pair hcd] at h2
  omega

/-! ### Lemma 14 -/

/-- **Lemma 14 (edge drop).** Let `Q` be closed under deleting an edge, and let `M = (V, E)` be
a member of `Q` (a finite linear 3-uniform hypergraph). Assume the conclusion of Lemma 9 for every
member of `Q` with at most `n(M) + 1` points. If `c ≠ d` are forced in `M` and lie in a common
edge `g`, then `s(M) = 3n + m − 9τ ≥ 7`. -/
theorem edge_drop (Q : Finset α → Finset (Finset α) → Prop) (hQ : EdgeDeletionClosed Q)
    {V : Finset α} {E : Finset (Finset α)} (hM : Q V E) (hH : IsHypergraph V E)
    (h9 : Lemma9Hyp Q (V.card + 1))
    {c d : α} (hcd : c ≠ d) (hc : Forced E c) (hd : Forced E d)
    {g : Finset α} (hg : g ∈ E) (hcg : c ∈ g) (hdg : d ∈ g) :
    7 ≤ slack V E := by
  have hs := h9 V (E.erase g) (hQ V E g hM hg) (hH.erase g) (Nat.le_succ _) c d
    (hH.subset g hg hcg) (hH.subset g hg hdg) hcd
    (forced_erase hH hcg hc hcg hc) (forced_erase hH hcg hc hdg hd)
    (no_common_edge_erase hH hg hcd hcg hdg)
  -- `s(M − g) = s(M) − 1`: same points, one edge fewer, same `τ`.
  have hτ := tau_erase_eq hH hcg hc
  have hm := Finset.card_erase_add_one hg
  unfold slack at hs ⊢
  rw [hτ] at hs
  omega

end OpenProblemsLab.E757.EdgeDrop
