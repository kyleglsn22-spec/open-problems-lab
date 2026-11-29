---
problem: Lin's Conjecture 5.1 (multivariable matrix Young inequality): for PSD A_1, …, A_m and p_j > 0 with ∑ 1/p_j = 1 there is a unitary U with U |A_1⋯A_m| U* ≤ ∑ A_j^{p_j}/p_j
source: Z. Pang, "Counterexamples to a multivariable matrix Young conjecture", arXiv:2607.11866 (v1, Jul 2026), Theorem 1; conjecture: M. Lin (2024), Conjecture 5.1
lean_statement: Lab/MatrixYoung/Main.lean (all definitions stated by us)
status: solved (formalized)
---

# Lin's multivariable matrix Young conjecture

## Statement
For `X ∈ M_n` write `|X| = (X*X)^{1/2}`. Ando's inequality (`m = 2`): there is a unitary `U` with
`U |AB*| U* ≤ |A|^p/p + |B|^q/q`. Lin's Conjecture 5.1 (as quoted by Pang): for positive semidefinite
`A_1, …, A_m ∈ M_n` and `p_1, …, p_m > 0` with `∑ 1/p_j = 1`, there is a unitary `U ∈ M_n` with
`U |A_1 ⋯ A_m| U* ≤ ∑_j A_j^{p_j}/p_j` (Loewner order).

## Known results
| Bound or result | Reference | Checked by us? |
| --- | --- | --- |
| `m = 2` is Ando's inequality (true) | Ando 1995 | No |
| False for every `m ≥ 4`: rank-one projections in `M_2` at angles `(j-1)π/(2(m-1))`, `p = (5/2, 5(m-2), …, 5(m-2), 5/2)`; top singular value `cos^{m-1}(π/(2(m-1))) ≥ 3√3/8 > 3/5 ≥ λ_max(RHS)` | Pang 2607.11866, Theorem 1 | `m = 4` yes (LY-1) |
| False for `m = 3`: explicit `3 × 3` PSD example, second eigenvalue | Pang 2607.11866, Theorem 2 | No |

## Claims
| ID | Claim | Author (person + AI/model) | Status | Evidence |
| --- | --- | --- | --- | --- |
| LY-1 | Lean: Lin's Conjecture 5.1 is false. For `m = 4`, `n = 2`, Pang's projections `A_j` onto the lines at angles `0, π/6, π/3, π/2` and `p = (5/2, 10, 10, 5/2)`, no unitary `U` satisfies `U |A_1A_2A_3A_4| U* ≤ ∑ A_j^{p_j}/p_j` | Kyle + Claude (Opus 5.5), 2026-11-28 | proved, internal audit pass with notes | `not_linConjecture`, `absM_eq`, `gap_psd`, `rpow_of_idem` in `Lab/MatrixYoung/Main.lean`; independent check `audit/matrix_young_check.py` |

Statement notes for the Auditor:
- `absM X = CFC.sqrt (Xᴴ * X)`; `(A i) ^ (p i)` is Mathlib's `CFC.rpow` (real power by functional
  calculus); `≤` is the Loewner order from `open scoped MatrixOrder`; the product is `(List.ofFn A).prod`
  (`A_1 * A_2 * ⋯ * A_m`, order matters); unitary means `U ∈ Matrix.unitaryGroup`.
- `LinConjecture` quantifies over all `n`, `m`, PSD complex matrices and `p_j > 0` (as in Pang's quote of
  Lin, his Conjecture 1 = Lin's Conjecture 5.1; Lin's original, LAA 698 (2024) 181–188, was not
  accessible to us). For `m ≥ 2`, `∑ 1/p_j = 1` with `p_j > 0` forces `p_j > 1` anyway.
- Proof route: projections are fixed by positive real powers (spectrum in `{0, 1}`); `A_1A_2A_3A_4 =
  [[0, c], [0, 0]]` with `c = 3√3/8`, so `|·| = c·A_4`; `(3/5)I − RHS = (w₁w₁ᴴ + w₂w₂ᴴ)/10` is PSD;
  conjugating by `U` gives `(3/5)I − c·A_4` PSD, whose `(2,2)` entry `3/5 − c` is negative.

## Dead ends
None.
