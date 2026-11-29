---
problem: Calvert–Vamanamurthy local-to-global question — if a real polynomial's only critical point is a local minimum, is it a global minimum? (open for quartics in ≥ 3 variables and cubics in ≥ 4 variables)
source: https://arxiv.org/abs/2611.02068 (H. Aduén, "The local-to-global minimum problem of Calvert and Vamanamurthy: a quartic counterexample in three variables and the cubic case in all dimensions", v1, Nov 2026, Thm 2.1; question: B. Calvert, M. K. Vamanamurthy, 1980)
lean_statement: Lab/CalvertVamanamurthy/Main.lean (all definitions stated by us)
status: quartic case in 3 variables answered NO (formalized); cubic case (answer yes, Thm 3.1) not formalized
---

# Calvert–Vamanamurthy local-to-global question

## Statement
For `p : ℝⁿ → ℝ` a polynomial: if `Crit(p) = {x₀}` and `x₀` is a local minimum, is `p(x) ≥ p(x₀)` for all `x`?
Calvert and Vamanamurthy (1980): no for every degree `≥ 5` and `n ≥ 2`; yes for quartics with `n = 2` and cubics with
`n = 2, 3`; quartics with `n ≥ 3` and cubics with `n ≥ 4` left open.

## Known results
| Bound or result | Reference | Checked by us? |
| --- | --- | --- |
| Counterexamples of each degree `≥ 5`, `n ≥ 2`; yes for quartics in 2 variables | Calvert–Vamanamurthy 1980 | No |
| No for quartics, `n = 3`: `p = y² + (1+y)z² + (z − x(1+y))²` (Crit = {0} even over ℂ; `p(3,−2,−3) = −5`); all `n ≥ 3` by adding `∑ w_j²` | 2611.02068, Thm 2.1, Cor. 2.3 | `n = 3` yes (CV-1) |
| Yes (vacuously) for cubics in every dimension: a cubic with a local minimum has another critical point | 2611.02068, Thm 3.1 | No |

## Claims
| ID | Claim | Author (person + AI) | Status | Evidence |
| --- | --- | --- | --- | --- |
| CV-1 | Lean: `CVProperty 3 4` is false. `p` has total degree ≤ 4, its only real critical point (zero of all `MvPolynomial.pderiv`) is `0`, `0` is a local minimum (`p ≥ 0` on `y > −1`), and `p(3, −2, −3) = −5 < 0 = p(0)` | Kyle + Claude, 2026-11-29 | proved, internal audit pass (2026-11-29) | `not_cvProperty_three_four`, `crit_iff`, `isLocalMin_p`, `eval_witness`, `totalDegree_p_le` in `Lab/CalvertVamanamurthy/Main.lean`; independent check `audit/calvert_vamanamurthy_check.py` (expands `p`: total degree exactly 4) |

Statement notes for the Auditor:
- `CVProperty n d`: for every `p : MvPolynomial (Fin n) ℝ` with `totalDegree ≤ d`, if the critical set is exactly
  `{x₀}` and `x₀` is a local minimum of `x ↦ eval x p`, then `eval x₀ p ≤ eval x p` for all `x`. Critical points
  are defined via formal partial derivatives `pderiv i`, which agree with real partial derivatives for polynomials.
- Degree "≤ 4" rather than "= 4": refuting the `≤ 4` statement is formally weaker than exhibiting an exact
  quartic, but the audit script shows `p` has total degree exactly 4 (monomial `x²y²`), and Thm 3.1 of the paper
  (not formalized) says no cubic can be a counterexample anyway.
- Only `n = 3` is formalized; Corollary 2.3 (`n ≥ 3`) adds `∑_{j ≥ 4} w_j²` and is a routine extension.

## Log
- 2026-11-29: CV-1 Lean proof (whole file < 10 s), audit script.

## Dead ends
- None.
