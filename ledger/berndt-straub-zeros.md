---
problem: Berndt–Straub Conjecture 7.9 — for a nonprincipal real Dirichlet character χ, every nonzero zero of a nonzero S_{2n}(x; χ, χ) lies on the unit circle
source: https://arxiv.org/abs/2610.18065 (S. Pathak, "On Berndt–Straub conjectures about zeros of generalized Ramanujan polynomials", v1, Oct 2026, Example after Thm 1.2; conjecture: B. C. Berndt, A. Straub, Conjecture 7.9)
lean_statement: Lab/BerndtStraub/Main.lean (all definitions stated by us)
status: disproved (formalized); companion Conjecture 7.3 (for R_k) proved true by Pathak (not formalized)
---

# Berndt–Straub conjecture on generalized Ramanujan polynomials

## Statement
For a Dirichlet character `χ` mod `L`, `B_{j,χ} = L^{j−1} ∑_{a=1}^{L} χ(a) B_j(a/L)` (equivalently
`∑_a χ(a) t e^{at}/(e^{Lt} − 1) = ∑_j B_{j,χ} t^j/j!`), and
`S_k(X; χ, ψ) = ∑_{s=0}^{k} B_{s,χ} B_{k−s,ψ}/(s!(k−s)!) (LX/M)^{k−s−1}`. Conjecture 7.9: for nonprincipal real `χ`, if
`S_{2n}(x; χ, χ) ≠ 0` then all its nonzero zeros have `|x| = 1`.

## Known results
| Bound or result | Reference | Checked by us? |
| --- | --- | --- |
| Conjecture 7.3 (zeros of `R_k(x; χ, ψ)` on the unit circle) is true | 2610.18065, Thm 1.1 | No |
| At most four nonzero zeros of `S_{2n}(x; χ, χ)` lie off the circle, all purely imaginary; none for primitive even `χ` | 2610.18065, Thm 1.2 | No |
| False: `S₆(x; χ₁₆₃, χ₁₆₃) = (21322561x⁴ + 64310700x² + 21322561)/12` has four zeros off the circle (`|x| ≈ 0.6158, 1.6238`) | 2610.18065, Example | Yes (BS-1) |

## Claims
| ID | Claim | Author (person + AI) | Status | Evidence |
| --- | --- | --- | --- | --- |
| BS-1 | Lean: `BerndtStraubConjecture` is false. For `χ₁₆₃ = (·/163)` (Mathlib `quadraticChar (ZMod 163)` with values in `ℚ`), the kernel computes `B_{j,χ₁₆₃}` for `j = 0..6` (`0, −1, 0, 13890, 0, −213225610, 0`) from the finite formula; `S₆` evaluates to `(21322561z⁴ + 64310700z² + 21322561)/12`; `z = i√r` with `r = (b + √(b² − 4a²))/(2a) > 1` is a zero with `‖z‖ = √r > 1` | Kyle + Claude, 2026-11-29 | proved, internal audit pass (2026-11-29) | `not_berndtStraubConjecture`, `gbSum_vals`, `aeval_S6`, `χ163_ne_one` in `Lab/BerndtStraub/Main.lean`; independent check `audit/berndt_straub_check.py` (B numbers from the generating function) |

Statement notes for the Auditor:
- "Real character" is formalized as `χ : DirichletCharacter ℚ L` (a real character takes values in `{0, ±1}`, so
  these are exactly the real characters; refuting the statement for them refutes the conjecture).
- `genBernoulli` uses the finite formula with exponent `(j : ℤ) − 1` (so `B_{0,χ} = L^{−1} ∑ χ(a)`).
- `S χ k` sums `s = 0..k` with exponent `k − s − 1` in `ℕ`; truncation only affects `s = k`, whose coefficient
  contains `B_{0,χ} = 0` for nonprincipal `χ` (and `B_{0,χ₁₆₃} = 0` is computed). `L = M` so `(LX/M) = X`.
- `χ163_apply` rewrites the quadratic character by Euler's criterion (`a^81`), via Mathlib's
  `quadraticChar_eq_pow_of_char_ne_two`; the 163-term sums are then evaluated by `decide +kernel`.

## Log
- 2026-11-29: BS-1 Lean proof (~12 s), audit script.

## Dead ends
- None.
