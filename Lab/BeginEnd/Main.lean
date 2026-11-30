import Mathlib

/-!
# BE-1: an 8-vertex counterexample to the Begin–End conjecture

Sambinelli, Nunes da Silva and Lee (2018) conjectured that a digraph is
*BE-diperfect* (every induced subdigraph has the Begin–End property) if and only if
it has no induced *blocking odd cycle*. Cai, Guo, Lei and Yang (Discrete Math. 2026)
refuted it. This file checks a small counterexample `D8` on 8 vertices, found by our
own SAT search (see `explorer/begin-end/`): `D8` has no induced blocking odd cycle, but
the maximum stable set `{0, 1, 2}` of `D8` admits no path partition in which every path
contains exactly one vertex of the stable set, placed at the start or the end of the path.
-/

namespace OpenProblemsLab.BeginEnd

section Defs

variable {V : Type*} [DecidableEq V]

/-- `S` is stable: no arc joins two of its vertices. -/
def IsStable (D : Digraph V) (S : Finset V) : Prop := ∀ u ∈ S, ∀ v ∈ S, ¬ D.Adj u v

/-- `S` is a maximum stable set of the induced subdigraph `D[X]`. -/
def IsMaxStable (D : Digraph V) (X S : Finset V) : Prop :=
  S ⊆ X ∧ IsStable D S ∧ ∀ T ⊆ X, IsStable D T → T.card ≤ S.card

/-- A directed path: a nonempty list of distinct vertices, consecutive ones joined by arcs. -/
def IsDiPath (D : Digraph V) (p : List V) : Prop := p ≠ [] ∧ p.Nodup ∧ List.IsChain D.Adj p

/-- `P` is a path partition of `D[X]`: vertex-disjoint directed paths covering exactly `X`. -/
def IsPathPartition (D : Digraph V) (X : Finset V) (P : List (List V)) : Prop :=
  (∀ p ∈ P, IsDiPath D p) ∧ P.flatten.Nodup ∧ ∀ v, v ∈ P.flatten ↔ v ∈ X

/-- `P` is an `S`-BE path partition: every path has exactly one vertex of `S`,
and that vertex is the first or the last vertex of the path. -/
def IsSBE (S : Finset V) (P : List (List V)) : Prop :=
  ∀ p ∈ P, (p.filter (· ∈ S)).length = 1 ∧ ∃ s ∈ S, p.head? = some s ∨ p.getLast? = some s

/-- `D[X]` has the Begin–End property. -/
def BEProperty (D : Digraph V) (X : Finset V) : Prop :=
  ∀ S, IsMaxStable D X S → ∃ P, IsPathPartition D X P ∧ IsSBE S P

/-- Every induced subdigraph of `D` has the Begin–End property. -/
def BEDiperfect (D : Digraph V) : Prop := ∀ X : Finset V, BEProperty D X

/-- `y i` is a source or a sink of the cycle `y`. -/
def IsSourceOrSink (D : Digraph V) {L : ℕ} (y : Fin L → V) (i : Fin L) : Prop :=
  (∀ j, ¬ D.Adj (y j) (y i)) ∨ (∀ j, ¬ D.Adj (y i) (y j))

/-- `D` has an induced blocking odd cycle: an induced subdigraph whose underlying graph is
the odd cycle `y 0, y 1, …, y (2k+2)` (arcs in either or both directions), in which the
two consecutive vertices `y 0` and `y 1` are each a source or a sink. -/
def HasInducedBlockingOddCycle (D : Digraph V) : Prop :=
  ∃ (k : ℕ) (y : Fin (2 * k + 3) → V), Function.Injective y ∧
    (∀ i j : Fin (2 * k + 3), (D.Adj (y i) (y j) ∨ D.Adj (y j) (y i)) ↔
      (j.val = (i.val + 1) % (2 * k + 3) ∨ i.val = (j.val + 1) % (2 * k + 3))) ∧
    IsSourceOrSink D y ⟨0, by omega⟩ ∧ IsSourceOrSink D y ⟨1, by omega⟩

end Defs

/-- The Begin–End conjecture (Sambinelli–Nunes da Silva–Lee 2018), for loopless digraphs. -/
def BeginEndConjecture : Prop :=
  ∀ (n : ℕ) (D : Digraph (Fin n)), (∀ v, ¬ D.Adj v v) →
    (BEDiperfect D ↔ ¬ HasInducedBlockingOddCycle D)

/-! ## Generic facts about `S`-BE path partitions -/

section Partition

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V] {D : Digraph V} {X S : Finset V} {P : List (List V)}

instance : Std.Symm (List.Disjoint (α := V)) := ⟨fun _ _ h => h.symm⟩

lemma same_path (hP : IsPathPartition D X P) {p q : List V} (hp : p ∈ P) (hq : q ∈ P)
    {v : V} (hvp : v ∈ p) (hvq : v ∈ q) : p = q := by
  by_contra hne
  exact (List.nodup_flatten.1 hP.2.1).2.forall hp hq hne hvp hvq

/-- `w` follows `v` on some path of `P`. -/
def Nx (P : List (List V)) (v w : V) : Prop :=
  ∃ p ∈ P, ∃ i, ∃ h : i + 1 < p.length, p[i] = v ∧ p[i + 1] = w

open Classical in
/-- The successor of `v` on its path, if any. -/
noncomputable def nxt (P : List (List V)) (v : V) : Option V :=
  if h : ∃ w, Nx P v w then some h.choose else none

lemma Nx_of_nxt {v w : V} (h : nxt P v = some w) : Nx P v w := by
  unfold nxt at h
  split_ifs at h with hex
  cases h; exact hex.choose_spec

lemma nxt_getElem (hP : IsPathPartition D X P) {p : List V} (hp : p ∈ P) (i : ℕ)
    (hi : i < p.length) : nxt P p[i] = p[i + 1]? := by
  have hnd : p.Nodup := (hP.1 p hp).2.1
  have key : ∀ w, Nx P p[i] w → ∃ h : i + 1 < p.length, p[i + 1] = w := by
    rintro w ⟨q, hq, j, hj, hqj, hqw⟩
    have hpq : q = p := same_path hP hq hp (hqj ▸ List.getElem_mem _) (List.getElem_mem _)
    subst hpq
    have hji : j = i := (hnd.getElem_inj_iff).1 hqj
    subst hji
    exact ⟨hj, hqw⟩
  by_cases hlt : i + 1 < p.length
  · have hN : Nx P p[i] p[i + 1] := ⟨p, hp, i, hlt, rfl, rfl⟩
    have hs : nxt P p[i] = some (⟨_, hN⟩ : ∃ w, Nx P p[i] w).choose := by
      unfold nxt; rw [dif_pos ⟨_, hN⟩]
    rw [hs, List.getElem?_eq_getElem hlt]
    obtain ⟨_, h2⟩ := key _ (⟨_, hN⟩ : ∃ w, Nx P p[i] w).choose_spec
    rw [← h2]
  · have hnone : ¬ ∃ w, Nx P p[i] w := fun ⟨w, hw⟩ => hlt (key w hw).1
    unfold nxt; rw [dif_neg hnone, List.getElem?_eq_none (by omega)]

lemma nxt_adj (hP : IsPathPartition D X P) {v w : V} (h : nxt P v = some w) : D.Adj v w := by
  obtain ⟨p, hp, i, hi, rfl, rfl⟩ := Nx_of_nxt h
  exact (hP.1 p hp).2.2.getElem i hi

lemma nxt_inj (hP : IsPathPartition D X P) {u u' w : V} (h : nxt P u = some w)
    (h' : nxt P u' = some w) : u = u' := by
  obtain ⟨p, hp, i, hi, rfl, hw⟩ := Nx_of_nxt h
  obtain ⟨q, hq, j, hj, rfl, hw'⟩ := Nx_of_nxt h'
  have hpq : q = p := same_path hP hq hp (hw' ▸ List.getElem_mem _) (hw ▸ List.getElem_mem _)
  subst hpq
  have : j + 1 = i + 1 := ((hP.1 q hq).2.1.getElem_inj_iff).1 (hw'.trans hw.symm)
  have hij : j = i := by omega
  subst hij; rfl

/-- Iterating a partial successor map. -/
def it (f : V → Option V) : ℕ → Option V → Option V
  | 0, x => x
  | k + 1, x => (it f k x).bind f

lemma it_none (f : V → Option V) (k : ℕ) : it f k none = none := by
  induction k with
  | zero => rfl
  | succ k ih => simp [it, ih]

lemma it_add (f : V → Option V) (a b : ℕ) (x : Option V) : it f (a + b) x = it f b (it f a x) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    show (it f (a + b) x).bind f = (it f b (it f a x)).bind f
    rw [ih]

lemma it_getElem (hP : IsPathPartition D X P) {p : List V} (hp : p ∈ P) (i k : ℕ)
    (h : i + k < p.length) : it (nxt P) k (some p[i]) = some p[i + k] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [it, ih (by omega), Option.bind_some]
    rw [nxt_getElem hP hp _ (by omega), List.getElem?_eq_getElem (by omega)]
    simp [Nat.add_assoc]

lemma it_getElem_none (hP : IsPathPartition D X P) {p : List V} (hp : p ∈ P) (i k : ℕ)
    (hi : i < p.length) (h : p.length ≤ i + k) : it (nxt P) k (some p[i]) = none := by
  obtain ⟨d, rfl⟩ : ∃ d, k = (p.length - 1 - i) + 1 + d := ⟨k - (p.length - 1 - i) - 1, by omega⟩
  rw [it_add, it_add]
  have h1 := it_getElem hP hp i (p.length - 1 - i) (by omega)
  rw [h1]
  have h2 : nxt P p[i + (p.length - 1 - i)] = none := by
    rw [nxt_getElem hP hp _ (by omega), List.getElem?_eq_none (by omega)]
  simp [it, h2, it_none]

lemma sbe_unique (hS : IsSBE S P) {p : List V} (hp : p ∈ P) {s t : V} (hs : s ∈ p) (ht : t ∈ p)
    (hsS : s ∈ S) (htS : t ∈ S) : s = t := by
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 (hS p hp).1
  have h1 : s ∈ p.filter (· ∈ S) := List.mem_filter.2 ⟨hs, by simpa using hsS⟩
  have h2 : t ∈ p.filter (· ∈ S) := List.mem_filter.2 ⟨ht, by simpa using htS⟩
  rw [ha, List.mem_singleton] at h1 h2
  rw [h1, h2]

lemma sbe_exists (hS : IsSBE S P) {p : List V} (hp : p ∈ P) : ∃ s ∈ p, s ∈ S := by
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 (hS p hp).1
  have : a ∈ p.filter (· ∈ S) := by rw [ha]; exact List.mem_singleton_self a
  rw [List.mem_filter] at this
  exact ⟨a, this.1, by simpa using this.2⟩

lemma mem_path (hP : IsPathPartition D X P) {v : V} (hv : v ∈ X) : ∃ p ∈ P, v ∈ p :=
  List.mem_flatten.1 ((hP.2.2 v).2 hv)

/-- The facts about the successor map that the finite check below uses. -/
lemma nxt_endpoint (hP : IsPathPartition D X P) (hS : IsSBE S P) {s : V} (hsX : s ∈ X)
    (hsS : s ∈ S) : nxt P s = none ∨ ∀ u, nxt P u ≠ some s := by
  obtain ⟨p, hp, hsp⟩ := mem_path hP hsX
  have hnd : p.Nodup := (hP.1 p hp).2.1
  obtain ⟨s', hs'S, hend⟩ := (hS p hp).2
  rcases hend with hh | hl
  · rw [List.head?_eq_getElem?, List.getElem?_eq_some_iff] at hh
    obtain ⟨h0, hh⟩ := hh
    have : s = s' := sbe_unique hS hp hsp (hh ▸ List.getElem_mem _) hsS hs'S
    subst this
    right
    intro u hu
    obtain ⟨q, hq, j, hj, _, hqj⟩ := Nx_of_nxt hu
    have hpq : q = p := same_path hP hq hp (hqj ▸ List.getElem_mem _) hsp
    subst hpq
    have := (hnd.getElem_inj_iff).1 (hqj.trans hh.symm)
    omega
  · rw [List.getLast?_eq_getElem?, List.getElem?_eq_some_iff] at hl
    obtain ⟨h0, hl⟩ := hl
    have : s = s' := sbe_unique hS hp hsp (hl ▸ List.getElem_mem _) hsS hs'S
    subst this
    left
    rw [← hl, nxt_getElem hP hp _ h0, List.getElem?_eq_none (by omega)]

lemma nxt_sep (hP : IsPathPartition D X P) (hS : IsSBE S P) {s t : V} (hsX : s ∈ X)
    (hsS : s ∈ S) (htS : t ∈ S) (hst : s ≠ t) (k : ℕ) : it (nxt P) k (some s) ≠ some t := by
  intro h
  obtain ⟨p, hp, hsp⟩ := mem_path hP hsX
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hsp
  by_cases hk : i + k < p.length
  · rw [it_getElem hP hp i k hk, Option.some_inj] at h
    exact hst (sbe_unique hS hp hsp (h ▸ List.getElem_mem _) hsS htS)
  · rw [it_getElem_none hP hp i k hi (by omega)] at h
    cases h

lemma nxt_cover [Fintype V] (hP : IsPathPartition D X P) (hS : IsSBE S P) {v : V} (hv : v ∈ X) :
    ∃ s ∈ S, ∃ k < Fintype.card V,
      it (nxt P) k (some s) = some v ∨ it (nxt P) k (some v) = some s := by
  obtain ⟨p, hp, hvp⟩ := mem_path hP hv
  have hlen : p.length ≤ Fintype.card V := (hP.1 p hp).2.1.length_le_card
  obtain ⟨s, hsp, hsS⟩ := sbe_exists hS hp
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hvp
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hsp
  refine ⟨_, hsS, ?_⟩
  by_cases hji : j ≤ i
  · obtain ⟨d, rfl⟩ : ∃ d, i = j + d := ⟨i - j, by omega⟩
    exact ⟨d, by omega, Or.inl (it_getElem hP hp j d hi)⟩
  · obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
    exact ⟨d, by omega, Or.inr (it_getElem hP hp i d hj)⟩

end Partition

/-! ## The digraph `D8` -/

/-- The 14 arcs of `D8`. Vertices `0, 1, 2` form the stable set `S`;
there are three digons `0 ↔ 4`, `2 ↔ 4`, `3 ↔ 7`. -/
def arcs : List (ℕ × ℕ) :=
  [(0, 4), (0, 5), (1, 7), (2, 4), (2, 5), (3, 1), (3, 7), (4, 0), (4, 1), (4, 2), (6, 2),
    (6, 3), (7, 3), (7, 5)]

def D8 : Digraph (Fin 8) where
  Adj u v := (u.val, v.val) ∈ arcs

instance : DecidableRel D8.Adj := fun u v => inferInstanceAs (Decidable ((u.val, v.val) ∈ arcs))

lemma D8_loopless : ∀ v, ¬ D8.Adj v v := by decide

/-- Underlying adjacency. -/
def E (u v : Fin 8) : Prop := D8.Adj u v ∨ D8.Adj v u

instance (u v : Fin 8) : Decidable (E u v) := inferInstanceAs (Decidable (_ ∨ _))

/-- `x` is a source or a sink with respect to its two cycle neighbours `u`, `w`. -/
def SS (x u w : Fin 8) : Prop := (¬ D8.Adj u x ∧ ¬ D8.Adj w x) ∨ (¬ D8.Adj x u ∧ ¬ D8.Adj x w)

instance (x u w : Fin 8) : Decidable (SS x u w) := inferInstanceAs (Decidable (_ ∨ _))

lemma ss_of {L : ℕ} {y : Fin L → Fin 8} {i : Fin L} (h : IsSourceOrSink D8 y i) (a b : Fin L) :
    SS (y i) (y a) (y b) :=
  h.imp (fun h => ⟨h a, h b⟩) (fun h => ⟨h a, h b⟩)

theorem no_blocking_3 :
    ∀ x0 : Fin 8, ∀ x1 : Fin 8, E x0 x1 → ∀ x2 : Fin 8, E x0 x2 → E x1 x2 → SS x0 x1 x2 → SS x1 x0 x2 → False := by
  decide +kernel

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
set_option maxRecDepth 100000 in
theorem no_blocking_5 :
    ∀ x0 : Fin 8, ∀ x1 : Fin 8, E x0 x1 → ∀ x2 : Fin 8, x0 ≠ x2 → ¬ E x0 x2 → E x1 x2 → ∀ x3 : Fin 8, x0 ≠ x3 → ¬ E x0 x3 → x1 ≠ x3 → ¬ E x1 x3 → E x2 x3 → ∀ x4 : Fin 8, E x0 x4 → x1 ≠ x4 → ¬ E x1 x4 → x2 ≠ x4 → ¬ E x2 x4 → E x3 x4 → SS x0 x1 x4 → SS x1 x0 x2 → False := by
  decide +kernel

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
set_option maxRecDepth 100000 in
theorem no_blocking_7 :
    ∀ x0 : Fin 8, ∀ x1 : Fin 8, E x0 x1 → ∀ x2 : Fin 8, x0 ≠ x2 → ¬ E x0 x2 → E x1 x2 → ∀ x3 : Fin 8, x0 ≠ x3 → ¬ E x0 x3 → x1 ≠ x3 → ¬ E x1 x3 → E x2 x3 → ∀ x4 : Fin 8, x0 ≠ x4 → ¬ E x0 x4 → x1 ≠ x4 → ¬ E x1 x4 → x2 ≠ x4 → ¬ E x2 x4 → E x3 x4 → ∀ x5 : Fin 8, x0 ≠ x5 → ¬ E x0 x5 → x1 ≠ x5 → ¬ E x1 x5 → x2 ≠ x5 → ¬ E x2 x5 → x3 ≠ x5 → ¬ E x3 x5 → E x4 x5 → ∀ x6 : Fin 8, E x0 x6 → x1 ≠ x6 → ¬ E x1 x6 → x2 ≠ x6 → ¬ E x2 x6 → x3 ≠ x6 → ¬ E x3 x6 → x4 ≠ x6 → ¬ E x4 x6 → E x5 x6 → SS x0 x1 x6 → SS x1 x0 x2 → False := by
  decide +kernel


theorem not_hasInducedBlockingOddCycle : ¬ HasInducedBlockingOddCycle D8 := by
  rintro ⟨k, y, hinj, hadj, hs0, hs1⟩
  have hk : 2 * k + 3 ≤ 8 := by simpa using Fintype.card_le_of_injective y hinj
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  · exact no_blocking_3 (y ⟨0, by omega⟩) (y ⟨1, by omega⟩) ((hadj ⟨0, by omega⟩ ⟨1, by omega⟩).2 (by decide)) (y ⟨2, by omega⟩) ((hadj ⟨0, by omega⟩ ⟨2, by omega⟩).2 (by decide)) ((hadj ⟨1, by omega⟩ ⟨2, by omega⟩).2 (by decide)) (ss_of hs0 _ _) (ss_of hs1 _ _)
  · exact no_blocking_5 (y ⟨0, by omega⟩) (y ⟨1, by omega⟩) ((hadj ⟨0, by omega⟩ ⟨1, by omega⟩).2 (by decide)) (y ⟨2, by omega⟩) (fun h => absurd (hinj h) (by decide)) (fun h => absurd ((hadj ⟨0, by omega⟩ ⟨2, by omega⟩).1 h) (by decide)) ((hadj ⟨1, by omega⟩ ⟨2, by omega⟩).2 (by decide)) (y ⟨3, by omega⟩) (fun h => absurd (hinj h) (by decide)) (fun h => absurd ((hadj ⟨0, by omega⟩ ⟨3, by omega⟩).1 h) (by decide)) (fun h => absurd (hinj h) (by decide)) (fun h => absurd ((hadj ⟨1, by omega⟩ ⟨3, by omega⟩).1 h) (by decide)) ((hadj ⟨2, by omega⟩ ⟨3, by omega⟩).2 (by decide)) (y ⟨4, by omega⟩) ((hadj ⟨0, by omega⟩ ⟨4, by omega⟩).2 (by decide)) (fun h => absurd (hinj h) (by decide)) (fun h => absurd ((hadj ⟨1, by omega⟩ ⟨4, by omega⟩).1 h) (by decide)) (fun h => absurd (hinj h) (by decide)) (fun h => absurd ((hadj ⟨2, by omega⟩ ⟨4, by omega⟩).1 h) (by decide)) ((hadj ⟨3, by omega⟩ ⟨4, by omega⟩).2 (by decide)) (ss_of hs0 _ _) (ss_of hs1 _ _)
  · exact no_blocking_7 (y ⟨0, by omega⟩) (y ⟨1, by omega⟩) ((hadj ⟨0, by omega⟩ ⟨1, by omega⟩).2 (by decide)) (y ⟨2, by omega⟩) (fun h => absurd (hinj h) (by decide)) (fun h => absurd ((hadj ⟨0, by omega⟩ ⟨2, by omega⟩).1 h) (by decide)) ((hadj ⟨1, by omega⟩ ⟨2, by omega⟩).2 (by decide)) (y ⟨3, by omega⟩) (fun h => absurd (hinj h) (by decide)) (fun h => absurd ((hadj ⟨0, by omega⟩ ⟨3, by omega⟩).1 h) (by decide)) (fun h => absurd (hinj h) (by decide)) (fun h => absurd ((hadj ⟨1, by omega⟩ ⟨3, by omega⟩).1 h) (by decide)) ((hadj ⟨2, by omega⟩ ⟨3, by omega⟩).2 (by decide)) (y ⟨4, by omega⟩) (fun h => absurd (hinj h) (by decide)) (fun h => absurd ((hadj ⟨0, by omega⟩ ⟨4, by omega⟩).1 h) (by decide)) (fun h => absurd (hinj h) (by decide)) (fun h => absurd ((hadj ⟨1, by omega⟩ ⟨4, by omega⟩).1 h) (by decide)) (fun h => absurd (hinj h) (by decide)) (fun h => absurd ((hadj ⟨2, by omega⟩ ⟨4, by omega⟩).1 h) (by decide)) ((hadj ⟨3, by omega⟩ ⟨4, by omega⟩).2 (by decide)) (y ⟨5, by omega⟩) (fun h => absurd (hinj h) (by decide)) (fun h => absurd ((hadj ⟨0, by omega⟩ ⟨5, by omega⟩).1 h) (by decide)) (fun h => absurd (hinj h) (by decide)) (fun h => absurd ((hadj ⟨1, by omega⟩ ⟨5, by omega⟩).1 h) (by decide)) (fun h => absurd (hinj h) (by decide)) (fun h => absurd ((hadj ⟨2, by omega⟩ ⟨5, by omega⟩).1 h) (by decide)) (fun h => absurd (hinj h) (by decide)) (fun h => absurd ((hadj ⟨3, by omega⟩ ⟨5, by omega⟩).1 h) (by decide)) ((hadj ⟨4, by omega⟩ ⟨5, by omega⟩).2 (by decide)) (y ⟨6, by omega⟩) ((hadj ⟨0, by omega⟩ ⟨6, by omega⟩).2 (by decide)) (fun h => absurd (hinj h) (by decide)) (fun h => absurd ((hadj ⟨1, by omega⟩ ⟨6, by omega⟩).1 h) (by decide)) (fun h => absurd (hinj h) (by decide)) (fun h => absurd ((hadj ⟨2, by omega⟩ ⟨6, by omega⟩).1 h) (by decide)) (fun h => absurd (hinj h) (by decide)) (fun h => absurd ((hadj ⟨3, by omega⟩ ⟨6, by omega⟩).1 h) (by decide)) (fun h => absurd (hinj h) (by decide)) (fun h => absurd ((hadj ⟨4, by omega⟩ ⟨6, by omega⟩).1 h) (by decide)) ((hadj ⟨5, by omega⟩ ⟨6, by omega⟩).2 (by decide)) (ss_of hs0 _ _) (ss_of hs1 _ _)

/-! ## `{0, 1, 2}` is a maximum stable set with no `S`-BE path partition -/

def S8 : Finset (Fin 8) := {0, 1, 2}

lemma isMaxStable_S8 : IsMaxStable D8 Finset.univ S8 := by
  refine ⟨Finset.subset_univ _, by unfold IsStable S8; decide, fun T _ hT => ?_⟩
  have key : ∀ T : Finset (Fin 8), IsStable D8 T → T.card ≤ 3 := by
    unfold IsStable; decide +kernel
  exact key T hT

/-- Out-neighbours in `D8`. -/
def outs : Fin 8 → List (Fin 8)
  | 0 => [4, 5] | 1 => [7] | 2 => [4, 5] | 3 => [1, 7]
  | 4 => [0, 1, 2] | 5 => [] | 6 => [2, 3] | 7 => [3, 5]

lemma adj_iff : ∀ u v : Fin 8, D8.Adj u v ↔ v ∈ outs u := by decide

def opts (v : Fin 8) : List (Option (Fin 8)) := none :: (outs v).map some

/-- The finite combinatorial core: no partial successor map on `D8` describes an
`S8`-BE path partition. -/
def Good (f : Fin 8 → Option (Fin 8)) : Prop :=
  (∀ s ∈ S8, f s = none ∨ ∀ u, f u ≠ some s) ∧
  (∀ u w, u ≠ w → f u ≠ none → f u ≠ f w) ∧
  (∀ s ∈ S8, ∀ t ∈ S8, s ≠ t → ∀ k : Fin 8, it f k.val (some s) ≠ some t) ∧
  (∀ v, ∃ s ∈ S8, ∃ k : Fin 8, it f k.val (some s) = some v ∨ it f k.val (some v) = some s)

instance (f : Fin 8 → Option (Fin 8)) : Decidable (Good f) := by unfold Good; infer_instance

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
set_option maxRecDepth 100000 in
theorem no_good_tuple : ∀ x0 ∈ opts 0, ∀ x1 ∈ opts 1, ∀ x2 ∈ opts 2, ∀ x3 ∈ opts 3,
    ∀ x4 ∈ opts 4, ∀ x5 ∈ opts 5, ∀ x6 ∈ opts 6, ∀ x7 ∈ opts 7,
    ¬ Good ![x0, x1, x2, x3, x4, x5, x6, x7] := by
  decide +kernel

theorem no_good (f : Fin 8 → Option (Fin 8)) (hf : ∀ v, f v ∈ opts v) : ¬ Good f := by
  have hfe : f = ![f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7] := by
    funext i; fin_cases i <;> rfl
  rw [hfe]
  exact no_good_tuple _ (hf 0) _ (hf 1) _ (hf 2) _ (hf 3) _ (hf 4) _ (hf 5) _ (hf 6) _ (hf 7)

theorem not_BEProperty : ¬ BEProperty D8 Finset.univ := by
  intro h
  obtain ⟨P, hP, hS⟩ := h S8 isMaxStable_S8
  apply no_good (nxt P)
  · intro v
    cases hv : nxt P v with
    | none => exact List.mem_cons_self
    | some w =>
      exact List.mem_cons_of_mem _ (List.mem_map_of_mem ((adj_iff v w).1 (nxt_adj hP hv)))
  · refine ⟨fun s hs => nxt_endpoint hP hS (Finset.mem_univ s) hs, ?_, ?_, ?_⟩
    · intro u w huw hu he
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hu
      exact huw (nxt_inj hP hx (he ▸ hx))
    · intro s hs t ht hst k
      exact nxt_sep hP hS (Finset.mem_univ s) hs ht hst k.val
    · intro v
      obtain ⟨s, hs, k, hk, h⟩ := nxt_cover (S := S8) hP hS (Finset.mem_univ v)
      exact ⟨s, hs, ⟨k, by simpa using hk⟩, h⟩

theorem not_BEDiperfect : ¬ BEDiperfect D8 := fun h => not_BEProperty (h Finset.univ)

/-- **BE-1.** The Begin–End conjecture is false: `D8` (8 vertices) has no induced
blocking odd cycle but is not BE-diperfect. -/
theorem not_beginEndConjecture : ¬ BeginEndConjecture := fun h =>
  not_BEDiperfect ((h 8 D8 D8_loopless).2 not_hasInducedBlockingOddCycle)

end OpenProblemsLab.BeginEnd
