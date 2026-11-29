---
problem: Mouchet's eight-point angular-energy conjecture (C₈) — for 8 distinct points in ℝ³ the sum over all triangles of the cosines of their angles is at most C₀ ≈ 79.5010779, attained by a square antiprism
source: https://arxiv.org/abs/2610.03207 (J. Zhao, "A counterexample to the exact eight-point angular-energy conjecture", v1, Oct 2026, Thm 1.2; conjecture: A. Mouchet, 2006, Conjecture 3 "(C₈)")
lean_statement: Lab/Mouchet/Main.lean (definitions in Lab/Mouchet/Basic.lean, all stated by us)
status: disproved (formalized); the true eight-point maximum is unknown
---

# Mouchet's eight-point angular-energy conjecture

## Statement
For distinct `x₁, …, x_N ∈ ℝ³`, `F_N = ∑_i ∑_{j<k; j,k≠i} ⟨x_j − x_i, x_k − x_i⟩ / (‖x_j − x_i‖ ‖x_k − x_i‖)`. Mouchet
conjectured that `sup F₈ = C₀ = 16 (4/5 + 1/√2 + 1/√5 + 4(1+√2)/(√5 √(5+4√2)) + (3+2√2)/√(5+4√2) − 1/(5+4√2))`,
attained by the square antiprism `A(h₀)`, `h₀ = √(1+2√2)/2`.

## Known results
| Bound or result | Reference | Checked by us? |
| --- | --- | --- |
| `F₈(A(489/500)) > F₈(A(h₀)) = C₀`; `F′(h₀) < 0` | 2610.03207, Thm 1.2 | Refutation yes (MC-1, with our own configuration) |
| Vertex-sum identity `2F_N = ∑_i (‖v_i‖² − (N−1))` | 2610.03207, Lemma 2.1 | Yes (`two_mul_angSum`) |

## Claims
| ID | Claim | Author (person + AI) | Status | Evidence |
| --- | --- | --- | --- | --- |
| MC-1 | Lean: `MouchetConjecture` (every 8 distinct points have `F₈ ≤ C₀`) is false. Witness with rational coordinates: square `(±1,0,−h/2), (0,±1,−h/2)` and its rotation by the angle with `cos = 4059/5741`, `sin = 4060/5741` (≈ 45.0007°) at `+h/2`, `h = 1383/1000`; `F₈ ≈ 79.5010799 > C₀ + 1.9·10⁻⁶` (slightly more than the paper's `A(489/500)`, which exceeds `C₀` by `1.74·10⁻⁶`) | Kyle + Claude, 2026-11-29 | proved, internal audit pass (2026-11-29) | `not_mouchetConjecture`, `lbSum_gt`, `tab_ok`, `C0_le` in `Lab/Mouchet/Main.lean`; `two_mul_angSum` in `Basic.lean`; independent check `audit/mouchet_check.py` (mpmath, 50 digits) |

Statement notes for the Auditor:
- `angSum` is exactly formula (1) of 2610.03207 with `dot`/`nrm` the Euclidean inner product and norm on
  `Fin 3 → ℝ` (defined by hand, not via Mathlib's sup norm on `Fin 3 → ℝ`).
- `MouchetConjecture` is only the upper-bound half of Mouchet's claim (`F₈ ≤ C₀` for distinct points). Refuting it
  refutes the full claim "sup = C₀, attained at `A(h₀)`".
- Proof route: every cosine of the rational configuration is `c/(√d_j √d_k)` with `c, d_j, d_k ∈ ℚ` (`dot_x`,
  `nrm_x`). `tab` gives 15-digit rational bounds for `1/√d` for the 6 distinct squared distances, checked by the
  kernel (`tab_ok`: `lo² d ≤ 1 ≤ hi² d`). `tlb` bounds each cosine from below (using `lo` or `hi` by the sign of
  `c`); the kernel adds the 168 bounds (`lbSum_gt`: more than `C0hi`), and `C0_le` bounds `C₀` above with
  15-digit bounds for `√2`, `√5`, `√(5+4√2)`. `two_mul_angSum` (the paper's Lemma 2.1) is proved but not needed
  for MC-1.

## Log
- 2026-11-29: MC-1 Lean proof (file builds in ~9 s), audit script.

## Dead ends
- Formalizing the paper's own antiprism `A(489/500)` directly: its coordinates involve `√2`, so every distance is a
  nested radical; a rational configuration with a Pythagorean rotation angle avoids this and has a larger margin.
