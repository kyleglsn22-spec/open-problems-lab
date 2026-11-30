---
problem: Ingram's Conjecture 4 (Hénon problem list, 2024): for all but finitely many δ ∈ ℚ, does every rational periodic point of every map f(x, y) = (y, y² + c − δx), c ∈ ℚ, have period dividing 2?
source: P. Ingram, §11 of the problem list on Hénon maps, Arnold Math. J. 10 (2024), Conjecture 4; negative answer: A. Ferudun, "Quadratic Hénon Maps over Q with Rational Cycles of Length Three and Four for Every Jacobian", zenodo 10.5281/zenodo.23445974 (eulersolve AMR-152-0049, Oct 2026, AI-assisted, unrefereed), Theorem 1.1
lean_statement: Lab/Ingram/Main.lean (`f`, `AllPeriodsDivideTwo`, `IngramConjecture`, `IngramConjecturePairs`, `IngramConjecturePerDelta`; our own definitions)
status: false as printed (literal, pairs and per-δ readings formalized); internal audit pass (2026-11-30, PR 1343 review)
---

# Ingram: rational periodic points of quadratic Hénon maps

## Statement
For `c, δ ∈ ℚ` let `f_{c,δ}(x, y) = (y, y² + c − δx)`. This is a quadratic Hénon map, with Jacobian `δ`, when
`δ ≠ 0`. The conjecture claims that, apart from finitely many Jacobians, only periods 1 and 2 occur over ℚ. It
follows Ingram's earlier conjecture that for `δ = −1` the periods are exactly 1, 2, 3, 4, 6, 8.

Ferudun points out that the interpolation construction in the same section already gives rational 4-cycles for
every `δ ∉ {0, 1}`. So the printed conjecture contradicts its own section, and it is probably not what was meant.
The novelty is modest. What is checked here is the statement exactly as printed.

## Known results
| Bound or result | Reference | Checked by us? |
| --- | --- | --- |
| Rational 3-cycle for every `δ ≠ 1` (`t = (1−δ)/4`, `c = −(29δ² − 38δ + 29)/16`) | Ferudun, Thm 1.1(a) | **Lean (IN-1)** |
| Rational 3-cycles for `δ = 1`, `c = −1 − (μ − 1/2)²`, `μ ≠ 0` | Ferudun, Thm 1.1(b) | **Lean (IN-1)** |
| Rational 4-cycle for every `δ ≠ 0` | Ferudun, Thm 1.1(c); implicit in Ingram's §11 | Python only |
| All rational 3-cycles are rational points on a cone over a nodal cubic | Ferudun, Thm 1.2 | No |

## Claims
| ID | Claim | Author (person + AI) | Status | Evidence |
| --- | --- | --- | --- | --- |
| IN-1 | Lean: `¬ IngramConjecture` (finitely many exceptional δ), `¬ IngramConjecturePairs` (finitely many exceptional pairs), `¬ IngramConjecturePerDelta` (for each δ, finitely many exceptional c; fails at δ = 1) | Kyle + Claude (Opus 5.5), 2026-11-30 (mathematics: Ferudun) | proved, internal audit pass (2026-11-30, PR 1343 review) | `not_ingramConjecture`, `not_ingramConjecturePairs`, `not_ingramConjecturePerDelta` in `Lab/Ingram/Main.lean`; Python `explorer/ingram/check.py` |

Scope: Ferudun's reading (R2) also has a weaker form, "for all but finitely many δ, finitely many exceptional c". Only
the "for every δ" form is in Lean. The weak form follows from Ferudun's Cor. 1.3 (infinitely many c for every δ ≠ 1),
which is not checked here.

Statement notes for the Auditor:
- `AllPeriodsDivideTwo c δ`: every `P ∈ ℚ²` with `f^[n] P = P` for some `n ≥ 1` satisfies `f^[2] P = P`. This is
  the same as saying every periodic point has period 1 or 2.
- `δ = 0` is allowed, as in Ferudun's reading of the printed text. The refutations never need it: the literal
  reading is refuted with a `δ` outside the given finite set and `≠ 1`, and the pairs reading reduces to it.
- The 3-cycle checks are polynomial identities (`ring`). Period ≠ 1, 2 follows because `f²P ≠ P`: it would force
  `t = 0` (so `δ = 1`), or `μ = 0`, respectively.
