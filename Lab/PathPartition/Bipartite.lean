import Mathlib

/-!
# Four colours can force eight monochromatic paths in `K_{n,n}`, for every `n ≥ 48`

Pokrovskiy conjectured that the vertices of every `r`-edge-coloured balanced complete bipartite graph
`K_{n,n}` can be partitioned into at most `2r - 1` monochromatic paths. Liu and Wu (arXiv:2611.06362,
Theorem 1.2) disproved this for `r = 4`: for every `n ≥ 60` they give a 4-colouring of `K_{n,n}` that
needs 8 paths. We get the same for every `n ≥ 48`.

Construction (`col`), `n = 48 + 4u + r` with `r < 4`.
* Left side: four classes `V₀, V₁, V₂, V₃` of sizes `2u + 29`, `2u + 17 + r`, `1`, `1` (`sL`).
* Right side: a vertex has a *type* `(a, b, e)` with colours `a ≠ b` and a bit `e`. It is joined to
  `V₀` in colour `a`, to `V₁` in colour `b`, and to `V₂`, `V₃` in the two remaining colours, in
  increasing order if `e = false` and decreasing order if `e = true` (`tcol`). Type `(a, b, true)` has
  one vertex; type `(a, b, false)` has three, plus `u` (and one more if `a < r`) when `b = a + 1`
  (mod 4) (`sR`). Liu–Wu use five vertices for each pair `(a, b)` and do not split by `e`.

Proof (`no_seven_paths`), following Liu–Wu §3.2.
1. Each right vertex sees the four left classes in four different colours, so a colour-`c` path meets
   at most one left class (`key_step`, `chain_const`).
2. A path alternates sides, so its numbers of left and right vertices differ by at most one
   (`countP_le`).
3. In each colour, a class `V₀` or `V₁` sees at most `13 + u` right vertices (`Nbound`), so `V₀` needs
   3 paths, `V₁` needs 2, and `V₂`, `V₃` need one each; with 7 paths these are all the paths.
4. The 3 paths at `V₀` miss a colour `a`; the 2 paths at `V₁` miss a colour `b ≠ a`. The four
   vertices of types `(a, b, false)` and `(a, b, true)` can then only lie on the paths through `V₂`
   and `V₃`. Each of these has one left vertex, hence at most two right vertices, all of one of the
   two types. Three plus one vertices cannot be covered that way (`core`).

Main result: `four_colours_eight_paths`.
-/

namespace Lab.PathPartition.Bipartite

open Finset

/-! ## Generic path facts -/

section Generic
variable {α : Type*}

/-- In a walk whose steps satisfy `R`, a set `p` containing no `R`-step cannot hold more than half
(plus one) of the vertices. -/
theorem countP_le_aux (R : α → α → Prop) (p : α → Bool)
    (hW : ∀ a b, p a = true → p b = true → ¬ R a b) :
    ∀ l : List α, l.IsChain R →
      (l.countP p ≤ l.countP (fun a => !p a) + 1) ∧
      (∀ a ∈ l.head?, p a = false → l.countP p ≤ l.countP (fun a => !p a))
  | [], _ => by simp
  | [a], _ => by
      cases h : p a <;> simp [h]
  | a :: b :: t, h => by
      rw [List.isChain_cons_cons] at h
      have ih := countP_le_aux R p hW (b :: t) h.2
      have hb' := ih.2 b (by simp)
      have ih1 := ih.1
      simp only [List.countP_cons] at ih1 hb' ⊢
      cases ha : p a
      · simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false]
        refine ⟨by omega, fun _ _ _ => by omega⟩
      · have hb : p b = false := by
          cases hpb : p b
          · rfl
          · exact absurd h.1 (hW a b ha hpb)
        have := hb' hb
        simp only [Bool.not_true, if_true, Bool.false_eq_true, if_false] at this ⊢
        refine ⟨by omega, fun x hx hx' => ?_⟩
        simp at hx; subst hx; simp [ha] at hx'

theorem countP_le (R : α → α → Prop) (p : α → Bool)
    (hW : ∀ a b, p a = true → p b = true → ¬ R a b) (l : List α) (h : l.IsChain R) :
    l.countP p ≤ l.countP (fun a => !p a) + 1 := (countP_le_aux R p hW l h).1

/-- Along a walk whose steps preserve `f`, every vertex has the value of the head. -/
theorem chain_const {β : Type*} (R : α → α → Prop) (f : α → β) (hR : ∀ a b, R a b → f a = f b) :
    ∀ (l : List α), l.IsChain R → ∀ a ∈ l.head?, ∀ v ∈ l, f v = f a
  | [], _ => by simp
  | [x], _ => by simp
  | x :: y :: t, h => by
      rw [List.isChain_cons_cons] at h
      intro a ha v hv
      simp at ha; subst ha
      have ih := chain_const R f hR (y :: t) h.2 y (by simp)
      rcases List.mem_cons.1 hv with rfl | hv
      · rfl
      · rw [ih v hv]; exact (hR _ _ h.1).symm

theorem countP_add_not (l : List α) (p : α → Bool) :
    l.countP p + l.countP (fun a => !p a) = l.length := by
  induction l with
  | nil => simp
  | cons a t ih => cases h : p a <;> simp [h] <;> omega

theorem countP_eq_card [DecidableEq α] (l : List α) (hl : l.Nodup) (p : α → Bool) :
    l.countP p = (l.toFinset.filter (fun a => p a = true)).card := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hl.filter _)]
  congr 1; ext a; simp

/-- If lists `P i` (without repetitions) partition a finite type, then summing the counts of a
predicate over the lists gives the number of elements satisfying it. -/
theorem sum_countP [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → List α) (hnd : ∀ i, (P i).Nodup) (hcov : ∀ v, ∃! i, v ∈ P i) (q : α → Bool) :
    ∑ i, (P i).countP q = (Finset.univ.filter (fun v => q v = true)).card := by
  have hU : (Finset.univ.filter (fun v => q v = true)) =
      Finset.univ.biUnion (fun i => (P i).toFinset.filter (fun v => q v = true)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      List.mem_toFinset]
    constructor
    · intro hv; obtain ⟨i, hi, _⟩ := hcov v; exact ⟨i, hi, hv⟩
    · rintro ⟨_, _, hv⟩; exact hv
  rw [hU, Finset.card_biUnion]
  · exact Finset.sum_congr rfl (fun i _ => countP_eq_card _ (hnd i) q)
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro v hvi hvj
    simp only [Finset.mem_filter, List.mem_toFinset] at hvi hvj
    obtain ⟨k, _, hk⟩ := hcov v
    exact hij ((hk i hvi.1).trans (hk j hvj.1).symm)

end Generic

/-! ## Paths in a complete bipartite graph -/

/-- Adjacency in colour `c` of the complete bipartite graph with sides `L`, `R`, coloured by
`col : L → R → Fin 4`. -/
def badj {L R : Type*} (col : L → R → Fin 4) (c : Fin 4) : L ⊕ R → L ⊕ R → Prop
  | .inl x, .inr y => col x y = c
  | .inr y, .inl x => col x y = c
  | .inl _, .inl _ => False
  | .inr _, .inr _ => False

/-- A monochromatic path of colour `c` in `K_{L,R}`: distinct vertices, consecutive ones on opposite
sides and joined in colour `c`. The empty list and single vertices are allowed. -/
def IsBipMonoPath {L R : Type*} (col : L → R → Fin 4) (c : Fin 4) (l : List (L ⊕ R)) : Prop :=
  l.Nodup ∧ l.IsChain (badj col c)

/-! ## The construction -/

/-- Right-vertex types `(a, b, e)`. -/
abbrev T := Fin 4 × Fin 4 × Bool

/-- The smaller of the two colours other than `a, b` (for `a ≠ b`). -/
def loT : Fin 4 → Fin 4 → Fin 4 := ![![1, 2, 1, 1], ![2, 0, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]]

/-- The larger of the two colours other than `a, b` (for `a ≠ b`). -/
def hiT : Fin 4 → Fin 4 → Fin 4 := ![![3, 3, 3, 2], ![3, 3, 3, 2], ![3, 3, 3, 1], ![2, 2, 1, 2]]

/-- The colour from a right vertex of type `t` to left class `j`. -/
def tcol (t : T) : Fin 4 → Fin 4 :=
  ![t.1, t.2.1, if t.2.2 then hiT t.1 t.2.1 else loT t.1 t.2.1,
    if t.2.2 then loT t.1 t.2.1 else hiT t.1 t.2.1]

/-- Left class sizes. -/
def sL (u r : ℕ) : Fin 4 → ℕ := ![2 * u + 29, 2 * u + 17 + r, 1, 1]

/-- Right type sizes. -/
def sR (u r : ℕ) (t : T) : ℕ :=
  if t.1 = t.2.1 then 0 else if t.2.2 then 1 else
    3 + (if t.2.1 = t.1 + 1 then u + (if t.1.val < r then 1 else 0) else 0)

/-- For a type that sees the classes in four distinct colours, the class it sees in colour `c`. -/
def keyR (c : Fin 4) (t : T) : Fin 4 :=
  if tcol t 0 = c then 0 else if tcol t 1 = c then 1 else if tcol t 2 = c then 2 else 3

theorem keyR_spec : ∀ (t : T) (j c : Fin 4), t.1 ≠ t.2.1 → tcol t j = c → keyR c t = j := by
  decide

theorem tcol_keyR : ∀ (t : T) (c : Fin 4), t.1 ≠ t.2.1 → tcol t (keyR c t) = c := by decide

theorem tcol_ne2 : ∀ a b : Fin 4, a ≠ b → tcol (a, b, false) 2 ≠ tcol (a, b, true) 2 := by decide

theorem tcol_ne3 : ∀ a b : Fin 4, a ≠ b → tcol (a, b, false) 3 ≠ tcol (a, b, true) 3 := by decide

theorem fin4_cases : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide

/-- In each colour, `V₀` and `V₁` see at most `13 + u` right vertices. -/
theorem Nbound (u r : ℕ) (j c : Fin 4) (hj : j.val < 2) :
    ∑ t : T, (if tcol t j = c then sR u r t else 0) ≤ 13 + u := by
  rcases fin4_cases j with rfl | rfl | rfl | rfl
  · rcases fin4_cases c with rfl | rfl | rfl | rfl <;>
    · simp only [Fintype.sum_prod_type, Fin.sum_univ_four, Fintype.sum_bool, tcol, sR]
      simp (config := {decide := true})
      split_ifs <;> omega
  · rcases fin4_cases c with rfl | rfl | rfl | rfl <;>
    · simp only [Fintype.sum_prod_type, Fin.sum_univ_four, Fintype.sum_bool, tcol, sR]
      simp (config := {decide := true})
      split_ifs <;> omega
  · simp at hj
  · simp at hj

/-! ## The counting core -/

/-- The arithmetic heart of the proof: seven paths with these counts cannot exist. `k i` is the
left class met by path `i`, `c i` its colour, `Lc i j` its number of vertices in class `j`, and
`Rc i t` its number of right vertices of type `t`. -/
theorem core (u r : ℕ) (k c : Fin 7 → Fin 4) (Lc : Fin 7 → Fin 4 → ℕ) (Rc : Fin 7 → T → ℕ)
    (hL0 : ∀ i j, j ≠ k i → Lc i j = 0)
    (hR0 : ∀ i t, Rc i t ≠ 0 → tcol t (k i) = c i)
    (hLR : ∀ i, Lc i (k i) ≤ (∑ t, Rc i t) + 1)
    (hRL : ∀ i, (∑ t, Rc i t) ≤ Lc i (k i) + 1)
    (hpL : ∀ j, ∑ i, Lc i j = sL u r j)
    (hpR : ∀ t, ∑ i, Rc i t = sR u r t) : False := by
  classical
  have hRle : ∀ i t, Rc i t ≤ sR u r t := fun i t =>
    hpR t ▸ Finset.single_le_sum (f := fun i => Rc i t) (by simp) (mem_univ i)
  have hN : ∀ i, (k i).val < 2 → Lc i (k i) ≤ 14 + u := by
    intro i hk
    have : ∑ t, Rc i t ≤ 13 + u := by
      calc ∑ t, Rc i t ≤ ∑ t : T, (if tcol t (k i) = c i then sR u r t else 0) := by
            apply sum_le_sum; intro t _
            split_ifs with h
            · exact hRle i t
            · by_contra hne; exact h (hR0 i t (by omega))
        _ ≤ 13 + u := Nbound u r (k i) (c i) hk
    have := hLR i; omega
  -- the paths meeting each class
  let S : Fin 4 → Finset (Fin 7) := fun j => univ.filter (fun i => k i = j ∧ Lc i j ≠ 0)
  have hsum : ∀ j, sL u r j = ∑ i ∈ S j, Lc i j := by
    intro j
    rw [← hpL j, sum_filter]
    apply sum_congr rfl; intro i _
    split_ifs with h
    · rfl
    · rcases not_and_or.1 h with h1 | h1
      · exact hL0 i j (Ne.symm h1)
      · push Not at h1; exact h1
  have hcard_le : ∀ j B, (∀ i ∈ S j, Lc i j ≤ B) → sL u r j ≤ (S j).card * B := by
    intro j B hB
    rw [hsum j]
    have := Finset.sum_le_card_nsmul (S j) (fun i => Lc i j) B hB
    simpa using this
  have hS0 : 3 ≤ (S 0).card := by
    have h := hcard_le 0 (14 + u) (by
      intro i hi; simp only [S, mem_filter, mem_univ, true_and] at hi
      have := hN i (by rw [hi.1]; decide); rw [hi.1] at this; exact this)
    by_contra hlt; push Not at hlt
    have : (S 0).card * (14 + u) ≤ 2 * (14 + u) := Nat.mul_le_mul_right _ (by omega)
    simp [sL] at h; omega
  have hS1 : 2 ≤ (S 1).card := by
    have h := hcard_le 1 (14 + u) (by
      intro i hi; simp only [S, mem_filter, mem_univ, true_and] at hi
      have := hN i (by rw [hi.1]; decide); rw [hi.1] at this; exact this)
    by_contra hlt; push Not at hlt
    have : (S 1).card * (14 + u) ≤ 1 * (14 + u) := Nat.mul_le_mul_right _ (by omega)
    simp [sL] at h; omega
  have hSpos : ∀ j : Fin 4, sL u r j = 1 → 1 ≤ (S j).card := by
    intro j hj
    by_contra h0; push Not at h0
    have : S j = ∅ := Finset.card_eq_zero.1 (by omega)
    have := hsum j; rw [‹S j = ∅›, sum_empty, hj] at this; exact absurd this one_ne_zero
  have hS2 := hSpos 2 rfl
  have hS3 := hSpos 3 rfl
  -- the classes' path sets are disjoint, so their sizes add up to at most 7
  have hfib : ∀ i, (∑ j, if k i = j ∧ Lc i j ≠ 0 then 1 else 0) =
      if Lc i (k i) ≠ 0 then 1 else 0 := by
    intro i
    rw [Finset.sum_eq_single (k i)]
    · simp
    · intro j _ hj; rw [if_neg]; exact fun h => hj h.1.symm
    · simp
  have htot : ∑ j, (S j).card = (univ.filter (fun i => Lc i (k i) ≠ 0)).card := by
    simp only [S, card_filter]
    rw [Finset.sum_comm]
    exact sum_congr rfl (fun i _ => hfib i)
  have h7 : (univ.filter (fun i : Fin 7 => Lc i (k i) ≠ 0)).card ≤ 7 := by
    have := card_filter_le (univ : Finset (Fin 7)) (fun i => Lc i (k i) ≠ 0); simpa using this
  rw [Fin.sum_univ_four] at htot
  have hall : ∀ i, Lc i (k i) ≠ 0 := by
    have hfull : (univ.filter (fun i : Fin 7 => Lc i (k i) ≠ 0)) = univ :=
      Finset.eq_univ_of_card _ (by simp only [Fintype.card_fin]; omega)
    intro i
    have : i ∈ univ.filter (fun i : Fin 7 => Lc i (k i) ≠ 0) := by rw [hfull]; exact mem_univ i
    simpa using this
  have hmemS : ∀ i, i ∈ S (k i) := fun i => by simp [S, hall i]
  have hc0 : (S 0).card = 3 := by omega
  have hc1 : (S 1).card = 2 := by omega
  have hc2 : (S 2).card = 1 := by omega
  have hc3 : (S 3).card = 1 := by omega
  -- the colours missed at V₀ and V₁
  obtain ⟨a, ha⟩ : ∃ a, a ∉ (S 0).image c := by
    by_contra h; push Not at h
    have h1 : (univ : Finset (Fin 4)) ⊆ (S 0).image c := fun a _ => h a
    have h2 := card_le_card h1
    have h3 := card_image_le (s := S 0) (f := c)
    simp at h2; omega
  obtain ⟨b, hb⟩ : ∃ b, b ∉ insert a ((S 1).image c) := by
    by_contra h; push Not at h
    have h1 : (univ : Finset (Fin 4)) ⊆ insert a ((S 1).image c) := fun a _ => h a
    have h2 := card_le_card h1
    have h3 := card_image_le (s := S 1) (f := c)
    have h4 := card_insert_le a ((S 1).image c)
    simp at h2; omega
  have hab : a ≠ b := fun h => hb (h ▸ mem_insert_self a _)
  have hb' : b ∉ (S 1).image c := fun h => hb (mem_insert_of_mem h)
  -- the paths through V₂ and V₃
  obtain ⟨i3, hi3⟩ := Finset.card_eq_one.1 hc2
  obtain ⟨i4, hi4⟩ := Finset.card_eq_one.1 hc3
  have hk3 : k i3 = 2 := by
    have : i3 ∈ S 2 := by rw [hi3]; exact mem_singleton_self _
    simp only [S, mem_filter] at this; exact this.2.1
  have hk4 : k i4 = 3 := by
    have : i4 ∈ S 3 := by rw [hi4]; exact mem_singleton_self _
    simp only [S, mem_filter] at this; exact this.2.1
  have hne34 : i3 ≠ i4 := fun h => by rw [h, hk4] at hk3; exact absurd hk3 (by decide)
  have huniq : ∀ i, k i = 2 → i = i3 := fun i hi => by
    have := hmemS i; rw [hi, hi3] at this; exact mem_singleton.1 this
  have huniq' : ∀ i, k i = 3 → i = i4 := fun i hi => by
    have := hmemS i; rw [hi, hi4] at this; exact mem_singleton.1 this
  -- vertices of types (a,b,·) avoid the paths at V₀ and V₁
  have hloc : ∀ e : Bool, ∀ i, Rc i (a, b, e) ≠ 0 → i = i3 ∨ i = i4 := by
    intro e i hi
    have hcol := hR0 i _ hi
    rcases fin4_cases (k i) with h | h | h | h
    · exfalso; rw [h] at hcol
      have : i ∈ S 0 := h ▸ hmemS i
      exact ha (mem_image.2 ⟨i, this, hcol.symm⟩)
    · exfalso; rw [h] at hcol
      have : i ∈ S 1 := h ▸ hmemS i
      exact hb' (mem_image.2 ⟨i, this, hcol.symm⟩)
    · exact Or.inl (huniq i h)
    · exact Or.inr (huniq' i h)
  have hsplit : ∀ e : Bool, sR u r (a, b, e) = Rc i3 (a, b, e) + Rc i4 (a, b, e) := by
    intro e
    rw [← hpR]
    apply Fintype.sum_eq_add i3 i4 hne34
    intro i ⟨h1, h2⟩
    by_contra h
    rcases hloc e i h with h' | h'
    · exact h1 h'
    · exact h2 h'
  -- each of these two paths has one left vertex, hence at most two right vertices
  have hL3 : Lc i3 2 = 1 := by
    have h := hsum 2; rw [hi3, sum_singleton] at h; simpa [sL] using h.symm
  have hL4 : Lc i4 3 = 1 := by
    have h := hsum 3; rw [hi4, sum_singleton] at h; simpa [sL] using h.symm
  have hpair : ∀ i, Rc i (a, b, false) + Rc i (a, b, true) ≤ ∑ t, Rc i t := by
    intro i
    have hne : ((a, b, false) : T) ≠ (a, b, true) := by simp
    rw [← sum_pair hne]
    exact sum_le_sum_of_subset (subset_univ _)
  have hR3 := hRL i3; rw [hk3, hL3] at hR3
  have hR4 := hRL i4; rw [hk4, hL4] at hR4
  have hp3 := hpair i3
  have hp4 := hpair i4
  -- and all of them have one type
  have hone3 : Rc i3 (a, b, false) = 0 ∨ Rc i3 (a, b, true) = 0 := by
    by_contra h; push Not at h
    have h1 := hR0 i3 _ h.1; have h2 := hR0 i3 _ h.2
    rw [hk3] at h1 h2; exact tcol_ne2 a b hab (h1.trans h2.symm)
  have hone4 : Rc i4 (a, b, false) = 0 ∨ Rc i4 (a, b, true) = 0 := by
    by_contra h; push Not at h
    have h1 := hR0 i4 _ h.1; have h2 := hR0 i4 _ h.2
    rw [hk4] at h1 h2; exact tcol_ne3 a b hab (h1.trans h2.symm)
  have hs1 : 3 ≤ sR u r (a, b, false) := by simp [sR, hab]
  have hs2 : sR u r (a, b, true) = 1 := by simp [sR, hab]
  have e1 := hsplit false
  have e2 := hsplit true
  omega

/-! ## The colouring and the path argument -/

/-- Left vertices: class `j` has `sL u r j` vertices. -/
abbrev VL (u r : ℕ) := Σ j : Fin 4, Fin (sL u r j)

/-- Right vertices: type `t` has `sR u r t` vertices. -/
abbrev VR (u r : ℕ) := Σ t : T, Fin (sR u r t)

/-- The colouring of `K_{VL, VR}`. -/
def col {u r : ℕ} (x : VL u r) (y : VR u r) : Fin 4 := tcol y.1 x.1

theorem valid_of_mem {u r : ℕ} (y : VR u r) : y.1.1 ≠ y.1.2.1 := by
  intro h
  have := y.2.isLt
  simp [sR, h] at this

/-- The left class that a vertex can reach in colour `c`. -/
def key {u r : ℕ} (c : Fin 4) : VL u r ⊕ VR u r → Fin 4
  | .inl x => x.1
  | .inr y => keyR c y.1

theorem key_step {u r : ℕ} (c : Fin 4) (v w : VL u r ⊕ VR u r) (h : badj col c v w) :
    key c v = key c w := by
  rcases v with x | y <;> rcases w with x' | y'
  · exact absurd h (by simp [badj])
  · exact (keyR_spec _ _ _ (valid_of_mem y') h).symm
  · exact keyR_spec _ _ _ (valid_of_mem y) h
  · exact absurd h (by simp [badj])

/-- Left vertices of class `j`. -/
def isL {u r : ℕ} (j : Fin 4) : VL u r ⊕ VR u r → Bool
  | .inl x => decide (x.1 = j)
  | .inr _ => false

/-- Right vertices of type `t`. -/
def isR {u r : ℕ} (t : T) : VL u r ⊕ VR u r → Bool
  | .inl _ => false
  | .inr y => decide (y.1 = t)

def isLeft {u r : ℕ} : VL u r ⊕ VR u r → Bool
  | .inl _ => true
  | .inr _ => false

theorem countP_left {u r : ℕ} (l : List (VL u r ⊕ VR u r)) :
    l.countP isLeft = ∑ j, l.countP (isL j) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons, Finset.sum_add_distrib, ih]
    rcases a with x | y
    · simp [isLeft, isL]
    · simp [isLeft, isL]

theorem countP_right {u r : ℕ} (l : List (VL u r ⊕ VR u r)) :
    l.countP (fun v => !isLeft v) = ∑ t, l.countP (isR t) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons, Finset.sum_add_distrib, ih]
    rcases a with x | y
    · simp [isLeft, isR]
    · simp [isLeft, isR]

theorem card_isL (u r : ℕ) (j : Fin 4) :
    (Finset.univ.filter (fun v : VL u r ⊕ VR u r => isL j v = true)).card = sL u r j := by
  have : (Finset.univ.filter (fun v : VL u r ⊕ VR u r => isL j v = true)) =
      (Finset.univ : Finset (Fin (sL u r j))).map
        ⟨fun i => Sum.inl ⟨j, i⟩, fun a b h => by simpa using h⟩ := by
    ext v
    rw [Finset.mem_filter, Finset.mem_map]
    rcases v with ⟨j', i⟩ | y
    · simp only [isL, decide_eq_true_eq,
        Finset.mem_univ, true_and]
      constructor
      · rintro rfl; exact ⟨i, rfl⟩
      · rintro ⟨k, hk⟩; exact (congrArg Sigma.fst (Sum.inl_injective hk)).symm
    · simp [isL]
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem card_isR (u r : ℕ) (t : T) :
    (Finset.univ.filter (fun v : VL u r ⊕ VR u r => isR t v = true)).card = sR u r t := by
  have : (Finset.univ.filter (fun v : VL u r ⊕ VR u r => isR t v = true)) =
      (Finset.univ : Finset (Fin (sR u r t))).map
        ⟨fun i => Sum.inr ⟨t, i⟩, fun a b h => by simpa using h⟩ := by
    ext v
    rw [Finset.mem_filter, Finset.mem_map]
    rcases v with x | ⟨t', i⟩
    · simp [isR]
    · simp only [isR, decide_eq_true_eq,
        Finset.mem_univ, true_and]
      constructor
      · rintro rfl; exact ⟨i, rfl⟩
      · rintro ⟨k, hk⟩; exact (congrArg Sigma.fst (Sum.inr_injective hk)).symm
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Main theorem on the blow-up: no seven vertex-disjoint monochromatic paths cover all vertices. -/
theorem no_seven_paths (u r : ℕ) (P : Fin 7 → List (VL u r ⊕ VR u r)) (c : Fin 7 → Fin 4)
    (hP : ∀ i, IsBipMonoPath col (c i) (P i)) (hcov : ∀ v, ∃! i, v ∈ P i) : False := by
  classical
  let k : Fin 7 → Fin 4 := fun i => match (P i).head? with
    | none => 0
    | some h => key (c i) h
  have hkey : ∀ i, ∀ v ∈ P i, key (c i) v = k i := by
    intro i v hv
    cases hh : (P i).head? with
    | none => simp at hh; rw [hh] at hv; simp at hv
    | some h =>
      have := chain_const (badj col (c i)) (key (c i)) (key_step (c i)) (P i) (hP i).2 h
        (by rw [hh]; simp) v hv
      simp only [k, hh]; exact this
  let Lc : Fin 7 → Fin 4 → ℕ := fun i j => (P i).countP (isL j)
  let Rc : Fin 7 → T → ℕ := fun i t => (P i).countP (isR t)
  have hL0 : ∀ i j, j ≠ k i → Lc i j = 0 := by
    intro i j hj
    simp only [Lc, List.countP_eq_zero]
    intro v hv hvj
    rcases v with x | y
    · simp only [isL, decide_eq_true_eq] at hvj
      have := hkey i _ hv; simp only [key] at this
      exact hj (hvj ▸ this)
    · simp [isL] at hvj
  have hR0 : ∀ i t, Rc i t ≠ 0 → tcol t (k i) = c i := by
    intro i t ht
    obtain ⟨v, hv, hvt⟩ := List.countP_pos_iff.1 (Nat.pos_of_ne_zero ht)
    rcases v with x | y
    · simp [isR] at hvt
    · simp only [isR, decide_eq_true_eq] at hvt
      have := hkey i _ hv; simp only [key] at this
      rw [← this, ← hvt]; exact tcol_keyR _ _ (valid_of_mem y)
  have hLsum : ∀ i, (P i).countP isLeft = Lc i (k i) := by
    intro i
    rw [countP_left, Finset.sum_eq_single (k i)]
    · intro j _ hj; exact hL0 i j hj
    · simp
  have hLR : ∀ i, Lc i (k i) ≤ (∑ t, Rc i t) + 1 := by
    intro i
    have h := countP_le (badj col (c i)) isLeft (by
      intro v w hv hw
      rcases v with x | y <;> rcases w with x' | y' <;> simp [isLeft, badj] at hv hw ⊢) (P i) (hP i).2
    rw [hLsum, countP_right] at h; exact h
  have hRL : ∀ i, (∑ t, Rc i t) ≤ Lc i (k i) + 1 := by
    intro i
    have h := countP_le (badj col (c i)) (fun v => !isLeft v) (by
      intro v w hv hw
      rcases v with x | y <;> rcases w with x' | y' <;> simp [isLeft, badj] at hv hw ⊢) (P i) (hP i).2
    have e : (fun a => !(fun v => !isLeft v) a) = (isLeft : VL u r ⊕ VR u r → Bool) := by
      funext v; simp
    rw [e, hLsum, countP_right] at h; exact h
  have hpL : ∀ j, ∑ i, Lc i j = sL u r j := by
    intro j
    rw [← card_isL u r j]
    exact sum_countP P (fun i => (hP i).1) hcov (isL j)
  have hpR : ∀ t, ∑ i, Rc i t = sR u r t := by
    intro t
    rw [← card_isR u r t]
    exact sum_countP P (fun i => (hP i).1) hcov (isR t)
  exact core u r k c Lc Rc hL0 hR0 hLR hRL hpL hpR

/-! ## The statement for `K_{n,n}` -/

theorem card_VL (u r : ℕ) : Fintype.card (VL u r) = 48 + 4 * u + r := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  simp [Fin.sum_univ_four, sL]
  omega

theorem card_VR (u r : ℕ) (hr : r < 4) : Fintype.card (VR u r) = 48 + 4 * u + r := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_four, Fintype.sum_bool, sR]
  simp (config := {decide := true})
  split_ifs <;> omega

/-- **Pokrovskiy's bipartite path-partition conjecture fails for four colours on every `K_{n,n}`
with `n ≥ 48`.** There is a four-colouring of the edges of `K_{n,n}` (left vertex `x`, right vertex
`y`, edge colour `col x y`) such that no seven (possibly empty) vertex-disjoint monochromatic paths
cover all `2n` vertices. -/
theorem four_colours_eight_paths (n : ℕ) (hn : 48 ≤ n) :
    ∃ col : Fin n → Fin n → Fin 4,
      ¬ ∃ (P : Fin 7 → List (Fin n ⊕ Fin n)) (c : Fin 7 → Fin 4),
        (∀ i, IsBipMonoPath col (c i) (P i)) ∧ ∀ v, ∃! i, v ∈ P i := by
  obtain ⟨u, r, hr, rfl⟩ : ∃ u r, r < 4 ∧ n = 48 + 4 * u + r :=
    ⟨(n - 48) / 4, (n - 48) % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  let eL : VL u r ≃ Fin (48 + 4 * u + r) := Fintype.equivFinOfCardEq (card_VL u r)
  let eR : VR u r ≃ Fin (48 + 4 * u + r) := Fintype.equivFinOfCardEq (card_VR u r hr)
  let e : VL u r ⊕ VR u r ≃ Fin (48 + 4 * u + r) ⊕ Fin (48 + 4 * u + r) := Equiv.sumCongr eL eR
  refine ⟨fun i j => col (eL.symm i) (eR.symm j), ?_⟩
  rintro ⟨P, c, hP, hcov⟩
  have hadj : ∀ (cc : Fin 4) (v w : Fin (48 + 4 * u + r) ⊕ Fin (48 + 4 * u + r)),
      badj (fun i j => col (eL.symm i) (eR.symm j)) cc v w → badj col cc (e.symm v) (e.symm w) := by
    intro cc v w h
    rcases v with x | y <;> rcases w with x' | y' <;> simpa [badj, e] using h
  refine no_seven_paths u r (fun i => (P i).map e.symm) c (fun i => ⟨?_, ?_⟩) ?_
  · exact (hP i).1.map e.symm.injective
  · rw [List.isChain_map]
    exact (hP i).2.imp (fun x y h => hadj (c i) x y h)
  · intro v
    obtain ⟨i, hi, hu⟩ := hcov (e v)
    refine ⟨i, ?_, ?_⟩
    · simp only [List.mem_map]; exact ⟨e v, hi, by simp⟩
    · intro j hj
      simp only [List.mem_map] at hj
      obtain ⟨x, hx, hxv⟩ := hj
      apply hu; rw [← hxv]; simpa using hx

end Lab.PathPartition.Bipartite
