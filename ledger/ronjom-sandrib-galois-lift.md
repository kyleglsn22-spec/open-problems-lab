---
problem: Rønjom–Sandrib Galois-ring lifting conjecture — an APN permutation polynomial over F_{2^m} cannot be lifted (coefficientwise) to a permutation polynomial of the Galois ring GR(2^k, m) for k > 1
source: https://arxiv.org/abs/2608.30808 (D. Bartoli, P. Stănică, "Reduced APN permutations and a disproof of the Galois-ring lifting conjecture", v3, Oct 2026, Thm 2.3, Remark 6.3, Thm 5.1; conjecture: S. Rønjom, A. Sandrib, Cryptogr. Commun. 18 (2026), Conjecture 2, doi:10.1007/s12095-026-00895-x, as paraphrased in 2608.30808)
lean_statement: Lab/RonjomSandrib/Basic.lean (statement `Conjecture`, all definitions stated by us); proof Lab/RonjomSandrib/Main.lean, certificates in Lab/RonjomSandrib/Table4.lean, Cert4_*.lean, Apn_*.lean
status: disproved (formalized), internal audit pass (2026-11-29)
---

# Rønjom–Sandrib: lifting APN permutations to Galois rings

## Statement
`GR(2^k, m) = (ZMod 2^k)[X]/(h)` with `h` monic of degree `m` and `h mod 2` irreducible, so its residue field is
`F_{2^m} = (ZMod 2)[X]/(h mod 2)`. A coefficientwise lift of `f ∈ F_{2^m}[x]` is any `F ∈ GR(2^k, m)[x]` whose
coefficients reduce to those of `f`. Conjecture 2 of Rønjom–Sandrib (as quoted in 2608.30808): an APN permutation
polynomial over `F_{2^m}` cannot be lifted to a permutation polynomial over `GR(2^k, m)` for `k > 1`.

## Known results
| Bound or result | Reference | Checked by us? |
| --- | --- | --- |
| A lift `F` permutes `GR(2^k, m)` (k > 1) iff `f` permutes `F_{2^m}` and `f'` has no zero | Rønjom–Sandrib Thm 2 (cited as 2608.30808 Thm 2.1) | No (RS-2 avoids it) |
| Counterexamples for every odd `m ≥ 5`, `3 ∤ m` (seven-term family over `F_2`), and a degree-18 family for `m = 5r`, `r` odd | 2608.30808, Thms 2.3, 2.4 | `m = 5` example of Remark 6.3, yes (RS-2) |
| Finite-field form ("every reduced APN permutation has a critical point") false at `m = 5` | 2608.30808 v1 Conj. 2; Lean certificate in the TrureTuring project (over `F_32` only, no Galois ring) | No |

## Claims
| ID | Claim | Author (person + AI) | Status | Evidence |
| --- | --- | --- | --- | --- |
| RS-2 | Lean: `Conjecture` is false. With `h = X^5 + X^2 + 1` and `F = X + X^2 + X^3 + X^9 + X^10 + X^18 + X^24` (the reduced form of `(x + x^8 + x^16)^3`, 2608.30808 Remark 6.3): `h mod 2` is irreducible, the reduction `f` of `F` is a permutation and APN on `F_32`, and `F` itself permutes all `1024` elements of `GR(4,5) = (ZMod 4)[X]/(h)`. The Galois-ring permutation is checked directly (inverse table), not via the Hensel-type criterion | Kyle + Claude, 2026-11-29 | proved, internal audit pass (2026-11-29) | `not_conjecture` in `Lab/RonjomSandrib/Main.lean` (statement in `Basic.lean`); independent brute force `audit/ronjom_sandrib_check.py` (also `k = 3`) |

Statement notes for the Auditor:
- The original Rønjom–Sandrib PDF was not reachable (ePrint 403); the wording is the paraphrase in 2608.30808 §1.
  Our `Conjecture` quantifies over every presentation `(ZMod 2^k)[X]/(h)` with `h` monic and `h mod 2`
  irreducible (`Irreducible (h.map (ZMod.castHom _ (ZMod 2)))`), every lift `F`, and uses
  `AdjoinRoot.map` for the reduction `GR → F_{2^m}`. The degree `m` only appears as `h.natDegree = m`.
- APN is stated for the evaluation map: `∀ a ≠ 0, ∀ b, #{x | f(x + a) − f(x) = b} ≤ 2` (`Set.ncard`).
- Method: coordinates in the power basis `1, θ, …, θ⁴` (`AdjoinRoot.powerBasis'`), multiplication by the explicit
  reduction `θ⁵ = −θ² − 1` (`φ_mul`, proved by `linear_combination`), then `decide +kernel` on `(ZMod n)⁵`:
  an inverse table for `F` (n = 4 and n = 2), absence of zero divisors (n = 2, gives irreducibility via
  `Ideal.span_singleton_prime`), and for APN that every derivative `D_a(v) = F(v + a) − F(v)`, `a ≠ 0`, has
  fibres inside `{x, x + a}` (n = 2). The checks are split over 16 + 8 small files (`Cert4_ij`, `Apn_abc`) so
  that each leanchecker replay stays below 7.6 GB.
