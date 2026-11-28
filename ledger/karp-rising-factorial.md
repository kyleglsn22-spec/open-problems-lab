---
problem: Karp's Conjecture 6 (2012): for a PF_∞ input (f_0, …, f_n), every zero of P_n^{(r)}(x) = n! [z^n] det[F(x+j-i, z)]_{i,j<r}, F(x,z) = ∑ f_k (x)_k z^k/k!, is real and negative, for each r ≥ 2
source: D. Karp, arXiv:1203.1482 (2012), §4, Conjecture 6; first disproved by R. Kielhorn, zenodo 10.5281/zenodo.21892106 (Aug 2026); counterexample checked here: A. Koide, "A Third-Order Counterexample to Karp's Real-Rootedness Conjecture", figshare 10.6084/m9.figshare.34592265 (Oct 2026), Theorem 1
lean_statement: Lab/Karp/Main.lean (all definitions stated by us)
status: solved (formalized)
---

# Karp's real-rootedness conjecture for Toeplitz determinants of rising factorial series

## Statement
Let `(x)_k = x(x+1)⋯(x+k-1)`, `F(x, z) = ∑_k f_k (x)_k z^k / k!` and
`D_r(x, z) = det [F(x + j - i, z)]_{i,j=0}^{r-1}`, `P_n^{(r)}(x) = n! [z^n] D_r(x, z)`.
Conjecture 6 (Karp 2012): if `(f_0, …, f_n)` is `PF_∞`, then all zeros of `P_n^{(r)}` are real and
negative for each `r ≥ 2`.

## Known results
| Bound or result | Reference | Checked by us? |
| --- | --- | --- |
| `r = 2` (Karp's Conjecture 3) is TRUE for positive `PF_∞` inputs | Zweiman, arXiv:2610.18895 | No |
| False for `r = 3`: `f_k = C(11,k)`, `n = 11`, `P_11^{(3)} = c (x+2)(x+3)·cubic` with a negative cubic discriminant (first known counterexample) | Kielhorn, zenodo 10.5281/zenodo.21892106 (Aug 2026) | Exact Python only (`audit/karp_check.py`) |
| False for `r = 3`: `∑ f_k z^k = (1+z)^6(1+18z)^3`, `n = 9`, `P_9^{(3)} = 1451520 (x+2) q(x)`, `disc q < 0`; `n = 9` is the least index and degree 5 the least generating degree allowing nonreal zeros at `r = 3` | Koide, figshare 34592265 (Oct 2026) | Counterexample yes (KR-1); minimality no |

## Claims
| ID | Claim | Author (person + AI/model) | Status | Evidence |
| --- | --- | --- | --- | --- |
| KR-1 | Lean: Karp's Conjecture 6 is false. For Koide's input, `P_9^{(3)}(x) = 1451520 (x+2) q(x)` for all complex `x`, and `q` has an explicit nonreal root `(-219138244189 + i√10054115528626434151)/(2·68941398643)` | Kyle + Claude (Opus 5.5), 2026-11-28 | proved, internal audit pass with notes | `not_karpConjecture`, `P_eq`, `exists_nonreal_root` in `Lab/Karp/Main.lean`; independent check `audit/karp_check.py` |

Statement notes for the Auditor:
- `F f N x` is a polynomial in `z` over `ℂ` for each fixed complex `x`; `D` is Mathlib's `Matrix.det` of
  the `r × r` matrix with entries `F(x + j - i)`; `P = n! · coeff_n`. The `n!` (Koide's convention; Karp's
  §4 text is inconsistent about it) does not change the zeros.
- `PF_∞` is replaced by its classical equivalent for finite nonnegative sequences (our form also forces `f_0 = c > 0`,
  a harmless restriction; every sequence satisfying it is `PF_∞`, the direction a disproof needs) (Aissen–Schoenberg–Whitney,
  Edrei): generating polynomial `= c ∏(1 + a_i z)`, `c > 0`, `a_i ≥ 0` (`RealRootedNonpos`). We did not prove
  this equivalence in Lean; it is a textbook theorem, and Zweiman (2610.18895, Def. 1.1) and Koide use it.
  Hypotheses `f ≥ 0`, support in `0..n`, and `P` not identically zero are extra and only weaken the conjecture.
- Proof route: `Matrix.det_fin_three`, coefficient of a triple product over antidiagonals, then `norm_num`/`ring`
  over `ℂ` (about 25 s, 7.4 GB build).

## Dead ends
Kielhorn's binomial example needs a nonreal root of a cubic; not formalized (Koide's quadratic factor is simpler).
