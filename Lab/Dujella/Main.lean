import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Int.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Dujella's conjecture on integral points of `y² = (ax+1)(bx+1)(cx+1)` is false (claim DU-1)

A Diophantine triple is a set `{a, b, c}` of distinct positive integers such that `ab + 1`,
`ac + 1` and `bc + 1` are perfect squares. A. Dujella, *Diophantine m-tuples and elliptic curves*
(Springer, 2024), Conjecture 1.4.5: the only integral `x`-coordinates on
`E : y² = (ax+1)(bx+1)(cx+1)` are `0`, `d₋`, `d₊` (and `-1` when `1 ∈ {a, b, c}`), where
`d± = a + b + c + 2abc ± 2√((ab+1)(ac+1)(bc+1))`. Dujella's list of open problems, Problem 4.8
(weaker): must every integral point with `x ≠ -1` make `ax+1`, `bx+1`, `cx+1` all squares?

A. Jurasić and M. Jurasić (arXiv:2608.22635v2, §4) answer both negatively. The least member of their
family is `{5, 115, c₁₅}` with the integral point `(x₁₅, c₁₅x₁₅ + 1)`, where
`c₁₅ = 19726599787079129775103071759543738099950374011720` and
`x₁₅ = 34307130064485443087135776973119544521652824368`; none of `5x+1`, `115x+1`, `cx+1` is a
square. We check this by exact integer arithmetic (non-squares via `r² < n < (r+1)²`).
-/

namespace OpenProblemsLab.Dujella

/-- `{a, b, c}` is a Diophantine triple. -/
def IsDiophantineTriple (a b c : ℤ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    IsSquare (a * b + 1) ∧ IsSquare (a * c + 1) ∧ IsSquare (b * c + 1)

/-- `(x, y)` is an integral point on `y² = (ax+1)(bx+1)(cx+1)`. -/
def OnCurve (a b c x y : ℤ) : Prop :=
  y ^ 2 = (a * x + 1) * (b * x + 1) * (c * x + 1)

/-- The regular extension values `d± = a + b + c + 2abc ± 2√((ab+1)(ac+1)(bc+1))`. -/
def dPlus (a b c : ℤ) : ℤ :=
  a + b + c + 2 * a * b * c + 2 * Int.sqrt ((a * b + 1) * (a * c + 1) * (b * c + 1))
def dMinus (a b c : ℤ) : ℤ :=
  a + b + c + 2 * a * b * c - 2 * Int.sqrt ((a * b + 1) * (a * c + 1) * (b * c + 1))

/-- **Dujella, Conjecture 1.4.5.** -/
def DujellaConjecture : Prop :=
  ∀ a b c x y : ℤ, IsDiophantineTriple a b c → OnCurve a b c x y →
    x = 0 ∨ x = dMinus a b c ∨ x = dPlus a b c ∨ (x = -1 ∧ (a = 1 ∨ b = 1 ∨ c = 1))

/-- **Dujella, Problem 4.8** (as a conjecture with a positive answer). -/
def Problem48 : Prop :=
  ∀ a b c x y : ℤ, IsDiophantineTriple a b c → OnCurve a b c x y → x ≠ -1 →
    IsSquare (a * x + 1) ∧ IsSquare (b * x + 1) ∧ IsSquare (c * x + 1)

theorem not_isSquare_of_between (n r : ℤ) (_hr : 0 ≤ r) (h1 : r ^ 2 < n) (h2 : n < (r + 1) ^ 2) :
    ¬ IsSquare n := by
  rintro ⟨s, rfl⟩
  have hs : s * s = |s| ^ 2 := by rw [sq_abs, sq]
  rw [hs] at h1 h2
  have a1 : r < |s| := lt_of_pow_lt_pow_left₀ 2 (abs_nonneg s) h1
  have a2 : |s| < r + 1 := lt_of_pow_lt_pow_left₀ 2 (by linarith) h2
  omega

def c15 : ℤ := 19726599787079129775103071759543738099950374011720
def x15 : ℤ := 34307130064485443087135776973119544521652824368
def y15 : ℤ := c15 * x15 + 1
def r15 : ℤ := 11352653892797768629624646028216643975264938392206824

theorem triple : IsDiophantineTriple 5 115 c15 := by
  refine ⟨by norm_num, by norm_num, by norm_num [c15], by norm_num, by norm_num [c15],
    by norm_num [c15], ⟨24, by norm_num⟩, ⟨9931414749943516928215699, by norm_num [c15]⟩,
    ⟨47629391928872028421837349, by norm_num [c15]⟩⟩

theorem onCurve : OnCurve 5 115 c15 x15 y15 := by
  unfold OnCurve y15 c15 x15; norm_num

theorem nonsq_a : ¬ IsSquare (5 * x15 + 1) :=
  not_isSquare_of_between _ 414168625468452421059455 (by norm_num)
    (by norm_num [x15]) (by norm_num [x15])

theorem nonsq_b : ¬ IsSquare (115 * x15 + 1) :=
  not_isSquare_of_between _ 1986282949988703385643139 (by norm_num)
    (by norm_num [x15]) (by norm_num [x15])

theorem nonsq_c : ¬ IsSquare (c15 * x15 + 1) :=
  not_isSquare_of_between _ 822656079188244103595988842624394490961227419722 (by norm_num)
    (by norm_num [x15, c15]) (by norm_num [x15, c15])

theorem sqrt_P : Int.sqrt ((5 * 115 + 1) * (5 * c15 + 1) * (115 * c15 + 1)) = r15 := by
  have h : (5 * 115 + 1) * (5 * c15 + 1) * (115 * c15 + 1) = r15 * r15 := by
    norm_num [c15, r15]
  rw [h, Int.sqrt_eq, Int.natAbs_of_nonneg (by norm_num [r15])]

/-- `d₋ < x₁₅ < d₊`, so `x₁₅` is neither of them. -/
theorem between : dMinus 5 115 c15 < x15 ∧ x15 < dPlus 5 115 c15 := by
  unfold dMinus dPlus
  rw [sqrt_P]
  constructor <;> norm_num [c15, x15, r15]

/-- **Dujella's Problem 4.8 has a negative answer.** -/
theorem not_problem48 : ¬ Problem48 := fun h =>
  nonsq_a (h 5 115 c15 x15 y15 triple onCurve (by norm_num [x15])).1

/-- **Dujella's Conjecture 1.4.5 is false.** -/
theorem not_dujellaConjecture : ¬ DujellaConjecture := fun h => by
  have hb := between
  rcases h 5 115 c15 x15 y15 triple onCurve with h0 | h1 | h2 | ⟨h3, _⟩
  · norm_num [x15] at h0
  · omega
  · omega
  · norm_num [x15] at h3

end OpenProblemsLab.Dujella
