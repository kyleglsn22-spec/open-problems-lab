import Lab.Erdos757.ConjectureA

/-!
# Erdős #757: deletion lemmas for a smallest counterexample to Conjecture A

Paper source: `explorer/erdos757/proof/README.md`, section 2 (proof-lead notes). Not new
mathematics on its own: these are the standard reductions for a smallest counterexample.

* `IsMinCounter E`: `E ∈ C` violates Conjecture A (`9|T| ≥ 3n + m + 1` for every transversal
  `T`) and every hypergraph in `C` (on the same vertex type) with fewer vertices satisfies A.
* `exists_minCounter`: any counterexample yields a smallest one, so
  `conjectureA_of_no_minCounter`: Conjecture A holds if no smallest counterexample exists.
* `deletion` (Lemma 0): if `Y ⊆ V` is nonempty and `S` meets every edge that meets `Y`, then
  `9|S| ≥ 3|Y| + e(Y) + 1`, where `e(Y)` counts the edges meeting `Y`.
* `deg_le_five`: every vertex has degree at most `5`.
* `three_card_L_add_deg_le`: if every edge through a vertex of `L` (not containing `v`) also
  contains `v`, then `3|L| + d(v) ≤ 5` (consequence 4 of the notes).
* `removal` (Lemma 0', transversal form): `9(τ(H) − τ(H − W)) ≥ 3|W| + e(W) + 1`;
  `subset_min_transversal`: if `e(W) ≥ 6|W| − 9` then `W` lies in a minimum transversal;
  `mem_min_transversal`: every vertex lies in a minimum transversal.
* `deg_eq_two_of_leaf`: the two partners of a degree-1 vertex have degree 2.

Convention: `n` is the number of vertices covered by edges (`verts E`), as in `ConjectureA`.
-/

namespace OpenProblemsLab.E757.ConjA

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α]

/-- `E` has no transversal `T` with `9|T| ≤ 3n + m`. -/
def Violates (E : Finset (Finset α)) : Prop :=
  ∀ T : Finset α, IsTransversal E T → 3 * (verts E).card + E.card + 1 ≤ 9 * T.card

/-- A smallest counterexample to Conjecture A (smallest among hypergraphs on the same type). -/
structure IsMinCounter (E : Finset (Finset α)) : Prop where
  inC : InC E
  violates : Violates E
  minimal : ∀ E' : Finset (Finset α), InC E' → (verts E').card < (verts E).card →
    ∃ T : Finset α, IsTransversal E' T ∧ 9 * T.card ≤ 3 * (verts E').card + E'.card

lemma Sparse.mono {E F : Finset (Finset α)} (hF : Sparse F) (h : E ⊆ F) : Sparse E :=
  fun S hS => (Nat.add_le_add_right (Finset.card_le_card (Finset.filter_subset_filter _ h)) 2).trans
    (hF S hS)

lemma InC.mono {E F : Finset (Finset α)} (hF : InC F) (h : E ⊆ F) : InC E :=
  ⟨hF.l3.mono h, hF.f7.mono h, hF.sparse.mono h⟩

/-- Every counterexample gives a smallest one. -/
theorem exists_minCounter (E : Finset (Finset α)) (hC : InC E) (hv : Violates E) :
    ∃ E' : Finset (Finset α), IsMinCounter E' := by
  induction hn : (verts E).card using Nat.strong_induction_on generalizing E with
  | _ k ih =>
  by_cases hmin : ∀ E' : Finset (Finset α), InC E' → (verts E').card < (verts E).card →
      ∃ T : Finset α, IsTransversal E' T ∧ 9 * T.card ≤ 3 * (verts E').card + E'.card
  · exact ⟨E, hC, hv, hmin⟩
  · push Not at hmin
    obtain ⟨E', hC', hlt, hno⟩ := hmin
    exact ih _ (hn ▸ hlt) E' hC' (fun T hT => by have := hno T hT; omega) rfl

/-- Conjecture A holds as soon as no smallest counterexample exists. -/
theorem conjectureA_of_no_minCounter
    (h : ∀ (β : Type) [DecidableEq β] (E : Finset (Finset β)), ¬ IsMinCounter E) :
    ConjectureA := by
  intro β _ E hC
  by_contra hno
  push Not at hno
  obtain ⟨E', hE'⟩ := exists_minCounter E hC (fun T hT => by have := hno T hT; omega)
  exact h β E' hE'

/-- The edges meeting `Y`. -/
def meet (E : Finset (Finset α)) (Y : Finset α) : Finset (Finset α) :=
  E.filter (fun e => ¬ Disjoint e Y)

lemma card_del_add_meet (E : Finset (Finset α)) (Y : Finset α) :
    (del E Y).card + (meet E Y).card = E.card :=
  Finset.card_filter_add_card_filter_not _

/-- **Lemma 0 (deletion).** -/
theorem deletion {E : Finset (Finset α)} (hE : IsMinCounter E) {Y S : Finset α}
    (hY : Y ⊆ verts E) (hYne : Y.Nonempty)
    (hS : ∀ e ∈ E, ¬ Disjoint e Y → (e ∩ S).Nonempty) :
    3 * Y.card + (meet E Y).card + 1 ≤ 9 * S.card := by
  have hdisj := verts_del_disjoint E Y
  have hsub : verts (del E Y) ∪ Y ⊆ verts E :=
    Finset.union_subset (verts_mono (del_subset E Y)) hY
  have hcardU := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at hcardU
  have hlt : (verts (del E Y)).card < (verts E).card := by
    have := hYne.card_pos; omega
  obtain ⟨T, hT, hTw⟩ := hE.minimal (del E Y) (hE.inC.mono (del_subset E Y)) hlt
  have hTS : IsTransversal E (T ∪ S) := by
    intro e he
    by_cases hd : Disjoint e Y
    · obtain ⟨y, hy⟩ := hT e (mem_del.2 ⟨he, hd⟩)
      exact ⟨y, Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hy).1,
        Finset.mem_union_left _ (Finset.mem_inter.1 hy).2⟩⟩
    · obtain ⟨y, hy⟩ := hS e he hd
      exact ⟨y, Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hy).1,
        Finset.mem_union_right _ (Finset.mem_inter.1 hy).2⟩⟩
  have hv := hE.violates _ hTS
  have := Finset.card_union_le T S
  have := card_del_add_meet E Y
  omega

/-- Every vertex of a smallest counterexample has degree at most `5`. -/
theorem deg_le_five {E : Finset (Finset α)} (hE : IsMinCounter E) {v : α} (hv : v ∈ verts E) :
    deg E v ≤ 5 := by
  have h := deletion hE (Y := {v}) (S := {v}) (Finset.singleton_subset_iff.2 hv)
    (Finset.singleton_nonempty v) (fun e _ hd => by
      obtain ⟨y, hye, hyY⟩ := Finset.not_disjoint_iff.1 hd
      exact ⟨y, Finset.mem_inter.2 ⟨hye, hyY⟩⟩)
  have hmeet : meet E {v} = E.filter (v ∈ ·) := by
    unfold meet
    congr 1
    ext e
    simp [Finset.disjoint_singleton_right]
  rw [hmeet] at h
  unfold deg
  simp at h
  omega

/-- **Consequence 4.** If `v ∉ L ⊆ V` and every edge through a vertex of `L` contains `v`,
then `3|L| + d(v) ≤ 5`. -/
theorem three_card_L_add_deg_le {E : Finset (Finset α)} (hE : IsMinCounter E) {v : α}
    (hv : v ∈ verts E) {L : Finset α} (hL : L ⊆ verts E) (hvL : v ∉ L)
    (hLv : ∀ e ∈ E, ∀ x ∈ L, x ∈ e → v ∈ e) : 3 * L.card + deg E v ≤ 5 := by
  have hsub : insert v L ⊆ verts E := Finset.insert_subset hv hL
  have hS : ∀ e ∈ E, ¬ Disjoint e (insert v L) → (e ∩ {v}).Nonempty := by
    intro e he hd
    obtain ⟨y, hye, hyY⟩ := Finset.not_disjoint_iff.1 hd
    rcases Finset.mem_insert.1 hyY with rfl | hyL
    · exact ⟨y, Finset.mem_inter.2 ⟨hye, Finset.mem_singleton_self y⟩⟩
    · exact ⟨v, Finset.mem_inter.2 ⟨hLv e he y hyL hye, Finset.mem_singleton_self v⟩⟩
  have h := deletion hE hsub (Finset.insert_nonempty v L) hS
  have hmeet : E.filter (v ∈ ·) ⊆ meet E (insert v L) := by
    intro e he
    obtain ⟨he, hve⟩ := Finset.mem_filter.1 he
    exact Finset.mem_filter.2 ⟨he, Finset.not_disjoint_iff.2 ⟨v, hve, Finset.mem_insert_self v L⟩⟩
  have := Finset.card_le_card hmeet
  rw [Finset.card_insert_of_notMem hvL, Finset.card_singleton] at h
  unfold deg
  omega

/-- **Lemma 0' (removal drops τ a lot), transversal form.** For nonempty `W ⊆ V` there is a
transversal `T₀` of `H − W` with `9|T₀| + 3|W| + e(W) + 1 ≤ 9|T|` for every transversal `T`
of `H`; that is, `9(τ(H) − τ(H − W)) ≥ 3|W| + e(W) + 1`. -/
theorem removal {E : Finset (Finset α)} (hE : IsMinCounter E) {W : Finset α}
    (hW : W ⊆ verts E) (hWne : W.Nonempty) :
    ∃ T₀ : Finset α, IsTransversal (del E W) T₀ ∧ T₀ ⊆ verts (del E W) ∧
      ∀ T : Finset α, IsTransversal E T → 9 * T₀.card + 3 * W.card + (meet E W).card + 1 ≤ 9 * T.card := by
  have hdisj := verts_del_disjoint E W
  have hsub : verts (del E W) ∪ W ⊆ verts E :=
    Finset.union_subset (verts_mono (del_subset E W)) hW
  have hcardU := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at hcardU
  have hlt : (verts (del E W)).card < (verts E).card := by
    have := hWne.card_pos; omega
  obtain ⟨T₀, hT₀, hw⟩ := hE.minimal (del E W) (hE.inC.mono (del_subset E W)) hlt
  have hc : (T₀ ∩ verts (del E W)).card ≤ T₀.card := Finset.card_le_card Finset.inter_subset_left
  refine ⟨T₀ ∩ verts (del E W), hT₀.inter_verts, Finset.inter_subset_right, fun T hT => ?_⟩
  have hv := hE.violates T hT
  have := card_del_add_meet E W
  omega

/-- **Consequence of Lemma 0'.** If `W` meets at least `6|W| − 9` edges, then `W` lies inside a
minimum transversal. With `W = {v}`: every vertex lies in a minimum transversal; with
`|W| = 2`: two vertices meeting at least `3` edges lie together in one. -/
theorem subset_min_transversal {E : Finset (Finset α)} (hE : IsMinCounter E) {W : Finset α}
    (hW : W ⊆ verts E) (hWne : W.Nonempty) (hm : 6 * W.card ≤ (meet E W).card + 9) :
    ∃ M : Finset α, W ⊆ M ∧ IsTransversal E M ∧ ∀ T : Finset α, IsTransversal E T → M.card ≤ T.card := by
  obtain ⟨T₀, hT₀, -, hineq⟩ := removal hE hW hWne
  refine ⟨T₀ ∪ W, Finset.subset_union_right, hT₀.of_del, fun T hT => ?_⟩
  have := hineq T hT
  have := Finset.card_union_le T₀ W
  omega

/-- Every vertex of a smallest counterexample lies in a minimum transversal. -/
theorem mem_min_transversal {E : Finset (Finset α)} (hE : IsMinCounter E) {v : α}
    (hv : v ∈ verts E) :
    ∃ M : Finset α, v ∈ M ∧ IsTransversal E M ∧ ∀ T : Finset α, IsTransversal E T → M.card ≤ T.card := by
  obtain ⟨M, hM, hT, hmin⟩ := subset_min_transversal hE (W := {v})
    (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v) (by simp)
  exact ⟨M, Finset.singleton_subset_iff.1 hM, hT, hmin⟩

/-- A vertex of degree `1` lies in only one edge. -/
lemma eq_of_deg_one {E : Finset (Finset α)} {u : α} (hd : deg E u = 1) {e : Finset α}
    (he : e ∈ E) (hu : u ∈ e) : ∀ f ∈ E, u ∈ f → f = e := by
  obtain ⟨g, hg⟩ := Finset.card_eq_one.1 hd
  have h1 : e ∈ E.filter (u ∈ ·) := Finset.mem_filter.2 ⟨he, hu⟩
  intro f hf huf
  have h2 : f ∈ E.filter (u ∈ ·) := Finset.mem_filter.2 ⟨hf, huf⟩
  rw [hg, Finset.mem_singleton] at h1 h2
  rw [h1, h2]

/-- **Leaves.** If `u` has degree `1`, with edge `{u, a, b}`, then `a` has degree `2`
(and so does `b`, by symmetry). -/
theorem deg_eq_two_of_leaf {E : Finset (Finset α)} (hE : IsMinCounter E) {u a b : α}
    (hua : u ≠ a) (hub : u ≠ b) (hab : a ≠ b) (he : ({u, a, b} : Finset α) ∈ E)
    (hu : deg E u = 1) : deg E a = 2 := by
  have hV : ∀ x ∈ ({u, a, b} : Finset α), x ∈ verts E := fun x hx => mem_verts.2 ⟨_, he, hx⟩
  have huV := hV u (by simp)
  have haV := hV a (by simp)
  have hbV := hV b (by simp)
  have honly := eq_of_deg_one hu he (by simp)
  -- `L(a) ⊇ {u}`
  have h1 := three_card_L_add_deg_le hE haV (L := {u}) (Finset.singleton_subset_iff.2 huV)
    (by simpa using hua.symm)
    (fun f hf x hx hxf => by
      rw [Finset.mem_singleton] at hx; subst hx; rw [honly f hf hxf]; simp)
  rw [Finset.card_singleton] at h1
  have hpos : 1 ≤ deg E a :=
    Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨he, by simp⟩⟩
  by_contra hne
  have ha1 : deg E a = 1 := by omega
  have honlya := eq_of_deg_one ha1 he (by simp)
  -- then `L(b) ⊇ {u, a}`, impossible
  have h2 := three_card_L_add_deg_le hE hbV (L := {u, a})
    (Finset.insert_subset huV (Finset.singleton_subset_iff.2 haV))
    (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨Ne.symm hub, Ne.symm hab⟩)
    (fun f hf x hx hxf => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · rw [honly f hf hxf]; simp
      · rw [honlya f hf hxf]; simp)
  rw [Finset.card_pair hua] at h2
  omega

end OpenProblemsLab.E757.ConjA
