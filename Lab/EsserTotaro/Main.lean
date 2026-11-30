import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# ET-1: Esser–Totaro Conjecture 7.4 fails in dimension 159

L. Esser and B. Totaro, *Log canonical pairs with conjecturally minimal volume*,
Manuscripta Math. 175 (2024), arXiv:2308.08034, §7, Conjecture 7.4: for every `n ≥ 2` the
numbers `m'_n` and `E_n` are relatively prime. (By their Proposition 7.3 this is equivalent to
the Esser–Totaro–Wang klt Calabi–Yau variety of dimension `n` having index `m'_n`.)

J. Liu (note "On a conjecture of Esser, Totaro, and Wang", May 2026, AI-assisted) found that
for `n = 159` (`r = 79`) the prime `53` divides both. We check this in Lean.

Definitions follow ET24 §3 (exponents `b_i`, alternating sums `B_I`) and §7 (`b'_{2r+1}`,
`E_{2r+1}`, `m'_{2r+1}`) for odd `n = 2r + 1`. Everything except the two halvings is a
polynomial expression, so we define it over an arbitrary commutative ring and transport the
integer values to `ZMod 2` and `ZMod 53` along the ring homomorphism `ℤ → ZMod p`.
-/

namespace OpenProblemsLab.EsserTotaro

open Finset

variable {R : Type*} [CommRing R]

/-- Sylvester's sequence `s_0 = 2`, `s_{j+1} = s_j (s_j - 1) + 1`, in any commutative ring. -/
def sylv : ℕ → R
  | 0 => 2
  | j + 1 => sylv j * (sylv j - 1) + 1

/-- ET24's alternating sum
`B_{i₁⋯i_k} = b_{i₁}⋯b_{i_k} − b_{i₁}⋯b_{i_{k−1}} + ⋯ + (−1)^{k−1} b_{i₁} + (−1)^k`
(so `B_∅ = 1`). -/
def altB (b : ℕ → R) (I : List ℕ) : R :=
  ∑ j ∈ range (I.length + 1), (-1) ^ j * ((I.take (I.length - j)).map b).prod

/-- The index list `r+1, r, r+2, r−1, …, r−1+i, r+2−i` (length `2(i−1)`), used for `b_{r+i}`. -/
def idxB (r i : ℕ) : List ℕ := (List.range (i - 1)).flatMap fun q => [r + 1 + q, r - q]

/-- The index list `r+1, r, …, 2r, 1` used for `t_1`. -/
def idxT (r : ℕ) : List ℕ := (List.range r).flatMap fun q => [r + 1 + q, r - q]

/-- The index list `1, 2r, …, r, r+1` used for `g_1`. -/
def idxG (r : ℕ) : List ℕ := (List.range r).flatMap fun q => [1 + q, 2 * r - q]

/-- One step of ET24's inductive definition: append
`b_{r+i} = 1 + (b_{r+1−i} − 1)^2 B_{r+1,r,…,r−1+i,r+2−i}` where `i = k + 1`. -/
def step (r : ℕ) (L : List R) (k : ℕ) : List R :=
  L ++ [1 + (L.getD (r - k) 0 - 1) ^ 2 * altB (fun j => L.getD j 0) (idxB r (k + 1))]

/-- The list `b_0, …, b_{2r+1}`: `b_i = s_i` for `i ≤ r`, then `b_{r+1}, …, b_{2r+1}`. -/
def bList (r : ℕ) : List R :=
  (List.range (r + 1)).foldl (step r) ((List.range (r + 1)).map sylv)

/-- Esser's exponent `b_j` (for `n = 2r + 1`). -/
def b (r j : ℕ) : R := (bList r).getD j 0

/-- `b_1 ⋯ b_{2r}`. -/
def P (r : ℕ) : R := ((List.range (2 * r)).map fun j => b r (j + 1)).prod

/-- `t_1 = B_{r+1,r,…,2r,1}`. -/
def t1 (r : ℕ) : R := altB (b r) (idxT r)

/-- `g_1 = B_{1,2r,…,r,r+1}`. -/
def g1 (r : ℕ) : R := altB (b r) (idxG r)

/-- `b'_{2r+1} = ½ (1 + b_1⋯b_{2r} + (s_1 − 1) B_{r+1,r,…,2r,1})`. -/
def bprime (r : ℕ) : ℤ := (1 + P r + (sylv 1 - 1) * t1 r) / 2

/-- `E_{2r+1} = ½ (b_1 ⋯ b_{2r} + 1)`. -/
def E (r : ℕ) : ℤ := (P r + 1) / 2

/-- `m'_{2r+1} = b_0 b'_{2r+1} B_{1,2r,…,r,r+1} − b_0 + 1`. -/
def mprime (r : ℕ) : ℤ := b r 0 * bprime r * g1 r - b r 0 + 1

/-- Esser–Totaro Conjecture 7.4, restricted to odd dimensions `n = 2r + 1 ≥ 3`
(the full conjecture, for all `n ≥ 2`, implies this). -/
def Conjecture74Odd : Prop := ∀ r : ℕ, 1 ≤ r → Int.gcd (mprime r) (E r) = 1

/-! ### A linear-time form of the alternating sum -/

/-- Horner form: `B_{i₁ I} = b_{i₁} B_I + (−1)^{|I|+1}`. -/
def altBrec (c : ℕ → R) : List ℕ → R
  | [] => 1
  | i :: I => c i * altBrec c I + (-1) ^ (I.length + 1)

theorem altB_nil (c : ℕ → R) : altB c [] = 1 := by simp [altB]

theorem altB_cons (c : ℕ → R) (i : ℕ) (I : List ℕ) :
    altB c (i :: I) = c i * altB c I + (-1) ^ (I.length + 1) := by
  rw [altB, List.length_cons, Finset.sum_range_succ, altB, Finset.mul_sum]
  simp only [Nat.sub_self, List.take_zero, List.map_nil, List.prod_nil, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [show I.length + 1 - j = (I.length - j) + 1 by omega, List.take_succ_cons, List.map_cons,
    List.prod_cons]
  exact mul_left_comm _ _ _

theorem altB_eq_rec (c : ℕ → R) (I : List ℕ) : altB c I = altBrec c I := by
  induction I with
  | nil => rw [altB_nil, altBrec]
  | cons i I ih => rw [altB_cons, ih, altBrec]

/-- `step` with the Horner form of the alternating sum. -/
def stepRec (r : ℕ) (L : List R) (k : ℕ) : List R :=
  L ++ [1 + (L.getD (r - k) 0 - 1) ^ 2 * altBrec (fun j => L.getD j 0) (idxB r (k + 1))]

theorem step_eq_stepRec (r : ℕ) (L : List R) (k : ℕ) : step r L k = stepRec r L k := by
  simp only [step, stepRec, altB_eq_rec]

/-! ### Certifying `bList` against an explicit table, one step at a time -/

theorem sylv_chain (t : List R) (n : ℕ) (h0 : t.getD 0 0 = 2)
    (h : ∀ j < n, t.getD j 0 * (t.getD j 0 - 1) + 1 = t.getD (j + 1) 0) :
    ∀ j ≤ n, sylv j = t.getD j 0 := by
  intro j hj
  induction j with
  | zero => rw [sylv, h0]
  | succ j ih => rw [sylv, ih (by omega), h j (by omega)]

theorem foldl_chain (r : ℕ) (t : List R)
    (h : ∀ k < r + 1, stepRec r (t.take (r + 1 + k)) k = t.take (r + 2 + k)) :
    ∀ n ≤ r + 1, (List.range n).foldl (step r) (t.take (r + 1)) = t.take (r + 1 + n) := by
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil,
      step_eq_stepRec, h n (by omega), show r + 1 + (n + 1) = r + 2 + n by omega]

theorem bList_chain (r : ℕ) (t : List R) (hlen : t.length = 2 * r + 2) (h0 : t.getD 0 0 = 2)
    (hs : ∀ j < r, t.getD j 0 * (t.getD j 0 - 1) + 1 = t.getD (j + 1) 0)
    (h : ∀ k < r + 1, stepRec r (t.take (r + 1 + k)) k = t.take (r + 2 + k)) :
    bList r = t := by
  have hinit : (List.range (r + 1)).map sylv = t.take (r + 1) := by
    apply List.ext_getElem
    · simp [hlen]; omega
    · intro j h1 h2
      simp only [List.length_map, List.length_range] at h1
      rw [List.getElem_map, List.getElem_range, List.getElem_take,
        sylv_chain t r h0 hs j (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : j < t.length)]
      rfl
  rw [bList, hinit, foldl_chain r t h (r + 1) le_rfl,
    show r + 1 + (r + 1) = t.length by omega, List.take_length]

/-! ### Sanity check against ET24 (dimension 3: `V' ⊂ P⁴(18,12,5,1,1)`, `μ₄₉₃`) -/

theorem dim3 : b 1 0 = (2 : ℤ) ∧ b 1 1 = (3 : ℤ) ∧ b 1 2 = (5 : ℤ) ∧ bprime 1 = 19 ∧
    E 1 = 8 ∧ mprime 1 = 493 := by
  decide +kernel

/-! ### Transport along ring homomorphisms -/

section map
variable {S : Type*} [CommRing S] (f : R →+* S)

theorem map_sylv (j : ℕ) : f (sylv j) = sylv j := by
  induction j with
  | zero => simp [sylv, map_ofNat]
  | succ j ih => simp [sylv, ih]

theorem map_altB (c : ℕ → R) (I : List ℕ) : f (altB c I) = altB (fun j => f (c j)) I := by
  simp [altB, map_sum, map_list_prod, List.map_map, Function.comp_def]

theorem getD_map (L : List R) (j : ℕ) : (L.map f).getD j 0 = f (L.getD j 0) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases L[j]? <;> simp

theorem map_step (r : ℕ) (L : List R) (k : ℕ) : (step r L k).map f = step r (L.map f) k := by
  simp only [step, List.map_append, List.map_cons, List.map_nil, getD_map, map_add, map_one,
    map_mul, map_pow, map_sub, map_altB]

theorem map_foldl (r : ℕ) (ks : List ℕ) (L : List R) :
    (ks.foldl (step r) L).map f = ks.foldl (step r) (L.map f) := by
  induction ks generalizing L with
  | nil => rfl
  | cons k ks ih => simp only [List.foldl_cons, ih, map_step]

theorem map_bList (r : ℕ) : (bList r).map f = bList r := by
  rw [bList, map_foldl, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  exact map_sylv f j

theorem map_b (r j : ℕ) : f (b r j) = b r j := by
  rw [b, ← getD_map, map_bList]; rfl

theorem map_P (r : ℕ) : f (P r) = P r := by
  simp [P, map_list_prod, List.map_map, Function.comp_def, map_b]

theorem map_t1 (r : ℕ) : f (t1 r) = t1 r := by
  simp [t1, map_altB, map_b]

theorem map_g1 (r : ℕ) : f (g1 r) = g1 r := by
  simp [g1, map_altB, map_b]

end map

/-! ### The computation at `r = 79` (`n = 159`) -/

/-- `b_0, …, b_159` modulo 53 (for `r = 79`). -/
def bv53 : List (ZMod 53) := [2, 3, 7, 43, 5, 21, 50, 13, 51, 7, 43, 5, 21, 50, 13, 51, 7, 43, 5, 21, 50, 13, 51, 7, 43, 5, 21, 50, 13, 51, 7, 43, 5, 21, 50, 13, 51, 7, 43, 5, 21, 50, 13, 51, 7, 43, 5, 21, 50, 13, 51, 7, 43, 5, 21, 50, 13, 51, 7, 43, 5, 21, 50, 13, 51, 7, 43, 5, 21, 50, 13, 51, 7, 43, 5, 21, 50, 13, 51, 7, 37, 47, 25, 52, 52, 23, 25, 13, 34, 13, 11, 5, 20, 39, 10, 11, 51, 49, 15, 6, 23, 49, 44, 42, 13, 32, 6, 39, 45, 21, 19, 20, 36, 49, 9, 17, 32, 25, 50, 31, 14, 27, 20, 11, 1, 6, 3, 15, 32, 25, 33, 6, 30, 1, 43, 23, 6, 46, 10, 42, 21, 27, 20, 6, 23, 21, 1, 16, 29, 27, 45, 20, 37, 30, 36, 2, 18, 42, 16, 35]

/-- `b_0, …, b_159` modulo 2 (for `r = 79`). -/
def bv2 : List (ZMod 2) := [2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0]

theorem bList53 : bList (R := ZMod 53) 79 = bv53 :=
  bList_chain 79 bv53 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem bList2 : bList (R := ZMod 2) 79 = bv2 :=
  bList_chain 79 bv2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem b53 : (b 79 : ℕ → ZMod 53) = fun j => bv53.getD j 0 := by
  funext j; rw [b, bList53]

theorem b2 : (b 79 : ℕ → ZMod 2) = fun j => bv2.getD j 0 := by
  funext j; rw [b, bList2]

theorem P53 : (P 79 : ZMod 53) = ((List.range 158).map fun j => bv53.getD (j + 1) 0).prod := by
  rw [P, b53]

theorem P2 : (P 79 : ZMod 2) = ((List.range 158).map fun j => bv2.getD (j + 1) 0).prod := by
  rw [P, b2]

theorem t1_53 : (t1 79 : ZMod 53) = altBrec (fun j => bv53.getD j 0) (idxT 79) := by
  rw [t1, b53, altB_eq_rec]

theorem t1_2 : (t1 79 : ZMod 2) = altBrec (fun j => bv2.getD j 0) (idxT 79) := by
  rw [t1, b2, altB_eq_rec]

theorem g1_53 : (g1 79 : ZMod 53) = altBrec (fun j => bv53.getD j 0) (idxG 79) := by
  rw [g1, b53, altB_eq_rec]

theorem two_dvd_P_add_one : (2 : ℤ) ∣ P 79 + 1 := by
  show ((2 : ℕ) : ℤ) ∣ _
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h1 := map_P (Int.castRingHom (ZMod 2)) 79
  simp only [eq_intCast] at h1
  push_cast
  rw [h1, P2]
  decide +kernel

theorem two_dvd_bprime_num : (2 : ℤ) ∣ 1 + P 79 + (sylv 1 - 1) * t1 79 := by
  show ((2 : ℕ) : ℤ) ∣ _
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h1 := map_P (Int.castRingHom (ZMod 2)) 79
  have h2 := map_t1 (Int.castRingHom (ZMod 2)) 79
  have h3 := map_sylv (Int.castRingHom (ZMod 2)) 1
  simp only [eq_intCast] at h1 h2 h3
  push_cast
  rw [h1, h2, h3, P2, t1_2]
  decide +kernel

theorem two_mul_27 : (2 : ZMod 53) * 27 = 1 := by decide

theorem fiftythree_dvd_E : (53 : ℤ) ∣ E 79 := by
  show ((53 : ℕ) : ℤ) ∣ _
  have hE : E 79 * 2 = P 79 + 1 := Int.ediv_mul_cancel two_dvd_P_add_one
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h := congrArg (fun z : ℤ => ((z : ZMod 53))) hE
  have h1 := map_P (Int.castRingHom (ZMod 53)) 79
  simp only [eq_intCast] at h1
  push_cast at h
  rw [h1] at h
  have h0 : (P 79 + 1 : ZMod 53) = 0 := by rw [P53]; decide +kernel
  calc ((E 79 : ℤ) : ZMod 53) = ((E 79 : ℤ) : ZMod 53) * 2 * 27 := by
        rw [mul_assoc, two_mul_27, mul_one]
    _ = 0 := by rw [h, h0, zero_mul]

theorem fiftythree_dvd_mprime : (53 : ℤ) ∣ mprime 79 := by
  have hB : bprime 79 * 2 = 1 + P 79 + (sylv 1 - 1) * t1 79 :=
    Int.ediv_mul_cancel two_dvd_bprime_num
  have h := congrArg (fun z : ℤ => ((z : ZMod 53))) hB
  have h1 := map_P (Int.castRingHom (ZMod 53)) 79
  have h2 := map_t1 (Int.castRingHom (ZMod 53)) 79
  have h3 := map_sylv (Int.castRingHom (ZMod 53)) 1
  have h4 := map_g1 (Int.castRingHom (ZMod 53)) 79
  have h5 := map_b (Int.castRingHom (ZMod 53)) 79 0
  simp only [eq_intCast] at h1 h2 h3 h4 h5
  push_cast at h
  rw [h1, h2, h3] at h
  have hb : ((bprime 79 : ℤ) : ZMod 53) =
      (1 + P 79 + (sylv 1 - 1) * t1 79 : ZMod 53) * 27 := by
    rw [← h, mul_assoc, two_mul_27, mul_one]
  show ((53 : ℕ) : ℤ) ∣ _
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, mprime]
  push_cast
  rw [hb, h4, h5, P53, t1_53, g1_53, b53]
  decide +kernel

/-- Liu's counterexample: `53` divides both `m'_159` and `E_159`. -/
theorem not_coprime_159 : 53 ∣ Int.gcd (mprime 79) (E 79) := by
  have := Int.dvd_gcd fiftythree_dvd_mprime fiftythree_dvd_E
  exact_mod_cast this

/-- Esser–Totaro Conjecture 7.4 is false (already in odd dimensions; `n = 159`). -/
theorem not_conjecture74Odd : ¬ Conjecture74Odd := by
  intro h
  have h1 := h 79 (by norm_num)
  have := not_coprime_159
  rw [h1] at this
  norm_num at this

end OpenProblemsLab.EsserTotaro
