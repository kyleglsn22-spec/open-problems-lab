import Lab.Mouchet.Basic

/-!
# MC-1: Mouchet's eight-point angular-energy conjecture is false

A. Mouchet (2006, Conjecture 3, "(C₈)") conjectured that for eight distinct points in `ℝ³` the
angular sum `F₈` (sum over all triangles of the cosines of their angles; see `angSum`) is at most
`C₀ = 16 (4/5 + 1/√2 + 1/√5 + 4(1+√2)/(√5 √(5+4√2)) + (3+2√2)/√(5+4√2) - 1/(5+4√2))`
(≈ 79.5010779), attained by a square antiprism. J. Zhao, arXiv:2610.03207 (v1, Theorem 1.2), showed
that the same antiprism family at separation `489/500` gives a larger value.

We use instead a configuration with **rational** coordinates, so that every cosine is
`c / (√d₁ √d₂)` with rational `c, d₁, d₂`: the square `(±1, 0, -h/2), (0, ±1, -h/2)` and the square
rotated by the angle with cosine `4059/5741` and sine `4060/5741` (a Pythagorean triple, about
`45.0007°`) at height `+h/2`, with `h = 1383/1000`. Its angular sum is ≈ 79.5010799, larger than
`C₀` by about `2·10⁻⁶`. Each `1/√d` is bounded by rationals with 15 digits (`tab`), each cosine is
bounded below accordingly (`tlb`), and the kernel adds up the 168 lower bounds (`lbSum_gt`).
-/

namespace OpenProblemsLab.Mouchet

/-- Mouchet's constant `C₀`. -/
noncomputable def C0 : ℝ :=
  16 * (4 / 5 + 1 / Real.sqrt 2 + 1 / Real.sqrt 5 +
    4 * (1 + Real.sqrt 2) / (Real.sqrt 5 * Real.sqrt (5 + 4 * Real.sqrt 2)) +
    (3 + 2 * Real.sqrt 2) / Real.sqrt (5 + 4 * Real.sqrt 2) - 1 / (5 + 4 * Real.sqrt 2))

/-- **Mouchet's conjecture (C₈)**, upper-bound part: every configuration of eight distinct points
has angular sum at most `C₀`. (Mouchet's full claim says moreover that `C₀` is attained by a
square antiprism; we refute the weaker upper-bound part.) -/
def MouchetConjecture : Prop := ∀ y : Fin 8 → V, Function.Injective y → angSum y ≤ C0

/-! ### The rational configuration -/

/-- Coordinates: a unit square (circumradius 1) at height `-h/2` and a rotated copy at `+h/2`. -/
def xq : Fin 8 → Fin 3 → ℚ :=
  ![![1, 0, -1383/2000], ![0, 1, -1383/2000], ![-1, 0, -1383/2000], ![0, -1, -1383/2000],
    ![4059/5741, 4060/5741, 1383/2000], ![-4060/5741, 4059/5741, 1383/2000],
    ![-4059/5741, -4060/5741, 1383/2000], ![4060/5741, -4059/5741, 1383/2000]]

/-- The configuration in `ℝ³`. -/
noncomputable def x : Fin 8 → V := fun i t => (xq i t : ℝ)

/-- Rational inner product of `x_j - x_i` and `x_k - x_i`. -/
def cq (i j k : Fin 8) : ℚ :=
  (xq j 0 - xq i 0) * (xq k 0 - xq i 0) + (xq j 1 - xq i 1) * (xq k 1 - xq i 1) +
    (xq j 2 - xq i 2) * (xq k 2 - xq i 2)

/-- Squared distance `|x_j - x_i|²`. -/
def d2q (i j : Fin 8) : ℚ := cq i j j

def tab : List (ℚ × ℚ × ℚ) := [
  ((2 : ℚ), (707106781186547/1000000000000000 : ℚ), (176776695296637/250000000000000 : ℚ)),
  ((14342747549/5741000000 : ℚ), (63267051676477/100000000000000 : ℚ), (632670516764771/1000000000000000 : ℚ)),
  ((14344747549/5741000000 : ℚ), (316313205273103/500000000000000 : ℚ), (632626410546207/1000000000000000 : ℚ)),
  ((4 : ℚ), (1/2 : ℚ), (500000000000001/1000000000000000 : ℚ)),
  ((30580747549/5741000000 : ℚ), (43328107945271/100000000000000 : ℚ), (433281079452711/1000000000000000 : ℚ)),
  ((30582747549/5741000000 : ℚ), (433266911720961/1000000000000000 : ℚ), (216633455860481/500000000000000 : ℚ))]

/-- Lower bound for `1/√d` from `tab` (`0` if `d` is not listed). -/
def rlo (d : ℚ) : ℚ := match tab.find? (fun e => e.1 = d) with | some e => e.2.1 | none => 0

/-- Upper bound for `1/√d` from `tab` (`0` if `d` is not listed, which `tab_ok` rules out). -/
def rhi (d : ℚ) : ℚ := match tab.find? (fun e => e.1 = d) with | some e => e.2.2 | none => 0

/-- Lower bound for the cosine at `x_i` of the triangle `x_i x_j x_k`. -/
def tlb (i j k : Fin 8) : ℚ :=
  if 0 ≤ cq i j k then cq i j k * rlo (d2q i j) * rlo (d2q i k)
  else cq i j k * rhi (d2q i j) * rhi (d2q i k)

/-- Sum of the 168 lower bounds. -/
def lbSum : ℚ := ∑ i, ∑ j, ∑ k, if i ≠ j ∧ i ≠ k ∧ j < k then tlb i j k else 0

/-- Kernel check: the table entries really bound `1/√d` for every distance in the configuration. -/
theorem tab_ok : ∀ i j : Fin 8, i ≠ j →
    0 < d2q i j ∧ 0 ≤ rlo (d2q i j) ∧ rlo (d2q i j) ^ 2 * d2q i j ≤ 1 ∧
      0 ≤ rhi (d2q i j) ∧ 1 ≤ rhi (d2q i j) ^ 2 * d2q i j := by
  decide +kernel

/-- A rational upper bound for `C₀`. -/
def C0hi : ℚ := 6832923940202365623217689515781985448364577768009980947341088/85947563497974206462308229492719649654177849590198210724325

/-- Kernel check: the 168 lower bounds add up to more than `C0hi`. -/
theorem lbSum_gt : C0hi < lbSum := by decide +kernel

/-! ### From the kernel checks to real numbers -/

lemma dot_x (i j k : Fin 8) : dot (x j - x i) (x k - x i) = (cq i j k : ℝ) := by
  simp only [dot, Fin.sum_univ_three, x, cq, Pi.sub_apply]
  push_cast
  ring

lemma nrm_x (i j : Fin 8) : nrm (x j - x i) = Real.sqrt (d2q i j) := by
  rw [nrm, dot_x]; rfl

lemma x_injective : Function.Injective x := by
  intro i j hij
  by_contra hne
  have h := (tab_ok i j hne).1
  have : (d2q i j : ℝ) = 0 := by
    show (cq i j j : ℝ) = 0
    rw [← dot_x, hij, sub_self]; simp [dot]
  have : d2q i j = 0 := by exact_mod_cast this
  linarith

lemma inv_sqrt_bounds (d lo hi : ℚ) (hd : 0 < d) (h1 : 0 ≤ lo) (h2 : lo ^ 2 * d ≤ 1)
    (h3 : 0 ≤ hi) (h4 : 1 ≤ hi ^ 2 * d) :
    (lo : ℝ) ≤ 1 / Real.sqrt d ∧ 1 / Real.sqrt d ≤ (hi : ℝ) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hr : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd'
  have hsq : Real.sqrt (d : ℝ) ^ 2 = d := Real.sq_sqrt hd'.le
  have h1' : (0 : ℝ) ≤ lo := by exact_mod_cast h1
  have h3' : (0 : ℝ) ≤ hi := by exact_mod_cast h3
  have h2' : (lo : ℝ) ^ 2 * d ≤ 1 := by exact_mod_cast h2
  have h4' : (1 : ℝ) ≤ (hi : ℝ) ^ 2 * d := by exact_mod_cast h4
  constructor
  · rw [le_div_iff₀ hr]
    nlinarith [mul_nonneg h1' hr.le]
  · rw [div_le_iff₀ hr]
    nlinarith [mul_nonneg h3' hr.le]

lemma tlb_le (i j k : Fin 8) (hj : i ≠ j) (hk : i ≠ k) :
    (tlb i j k : ℝ) ≤ dot (x j - x i) (x k - x i) / (nrm (x j - x i) * nrm (x k - x i)) := by
  obtain ⟨dj, l1, l2, u1, u2⟩ := tab_ok i j hj
  obtain ⟨dk, m1, m2, v1, v2⟩ := tab_ok i k hk
  obtain ⟨bj1, bj2⟩ := inv_sqrt_bounds _ _ _ dj l1 l2 u1 u2
  obtain ⟨bk1, bk2⟩ := inv_sqrt_bounds _ _ _ dk m1 m2 v1 v2
  rw [dot_x, nrm_x, nrm_x]
  have e : (cq i j k : ℝ) / (Real.sqrt (d2q i j) * Real.sqrt (d2q i k)) =
      (cq i j k : ℝ) * ((1 / Real.sqrt (d2q i j)) * (1 / Real.sqrt (d2q i k))) := by
    field_simp
  rw [e]
  have l1' : (0 : ℝ) ≤ rlo (d2q i j) := by exact_mod_cast l1
  have m1' : (0 : ℝ) ≤ rlo (d2q i k) := by exact_mod_cast m1
  have pj : (0 : ℝ) ≤ 1 / Real.sqrt (d2q i j) := l1'.trans bj1
  have pk : (0 : ℝ) ≤ 1 / Real.sqrt (d2q i k) := m1'.trans bk1
  unfold tlb
  split_ifs with hc
  · have hc' : (0 : ℝ) ≤ cq i j k := by exact_mod_cast hc
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul bj1 bk1 m1' pj) hc'
  · have hc' : (cq i j k : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (not_le.mp hc))
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonpos_left (mul_le_mul bj2 bk2 pk (pj.trans bj2)) hc'

theorem lbSum_le_angSum : (lbSum : ℝ) ≤ angSum x := by
  unfold lbSum angSum
  push_cast
  refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun k _ => ?_)))
  split_ifs with h
  · exact tlb_le i j k h.1 h.2.1
  · simp

theorem C0_le : C0 ≤ (C0hi : ℝ) := by
  have s2 : (((282842712474619/200000000000000) : ℚ) : ℝ) ≤ Real.sqrt 2 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have s2' : Real.sqrt 2 ≤ (((176776695296637/125000000000000) : ℚ) : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have s5 : (((2236067977499789/1000000000000000) : ℚ) : ℝ) ≤ Real.sqrt 5 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have sr : (((16322418823119/5000000000000) : ℚ) : ℝ) ≤ Real.sqrt (5 + 4 * Real.sqrt 2) :=
    Real.le_sqrt_of_sq_le (by push_cast at s2 ⊢; nlinarith)
  push_cast at s2 s2' s5 sr
  have hC : (C0hi : ℝ) = 16 * (4 / 5 + 1 / (282842712474619/200000000000000) + 1 / (2236067977499789/1000000000000000) + 4 * (1 + (176776695296637/125000000000000)) / ((2236067977499789/1000000000000000) * (16322418823119/5000000000000)) +
      (3 + 2 * (176776695296637/125000000000000)) / (16322418823119/5000000000000) - 1 / (5 + 4 * (176776695296637/125000000000000))) := by
    norm_num [C0hi]
  rw [hC, C0]
  gcongr

/-- **Mouchet's conjecture (C₈) is false.** -/
theorem not_mouchetConjecture : ¬ MouchetConjecture := by
  intro h
  have h1 := h x x_injective
  have h2 := lbSum_le_angSum
  have h3 := C0_le
  have h4 : (C0hi : ℝ) < lbSum := by exact_mod_cast lbSum_gt
  linarith

end OpenProblemsLab.Mouchet
