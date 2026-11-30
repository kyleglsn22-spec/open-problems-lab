# ES-1: the Jones–Levy eventual stability conjecture (number fields) is false

**Status:** Lean-checked (`Lab/EventualStability/Main.lean`), standard axioms only.

## Statement

R. Jones and A. Levy, *Eventually stable rational functions*, Int. J. Number Theory 13 (2017)
2299–2318, arXiv:1603.00673v2 (statement checked against arXiv v2, not the journal text). Definition 1.1: `(φ, α)` is eventually stable if, writing
`φⁿ = fₙ/gₙ` in lowest terms, the number of irreducible factors of `fₙ − α gₙ` in `K[z]` (with
multiplicity) is bounded independently of `n`. Conjecture 1.2(1) ("everywhere eventual stability"):
if `K` is a number field, `deg φ ≥ 2` and `α ∈ P¹(K)` is not periodic under `φ`, then `(φ, α)` is
eventually stable over `K`. (Jones–Levy note it is known for power maps when `α` is not a root of
unity; the root-of-unity case is exactly where it fails.)

## Counterexample (not ours)

T. J. Tucker and Z. Zhu, *A counterexample to the eventual stability conjecture*, arXiv:2610.28688v1
(October 2026), Theorem 1.2: `K = ℚ`, `φ = z⁶`, `α = −1`. The orbit is `−1 ↦ 1 ↦ 1`, so `−1` is not
periodic, but `z^(6ⁿ) + 1 = ∏_{j=0}^{n} Φ_{2^{n+1}3^j}(z)` has `n + 1` irreducible factors.
Their Theorem 2.1 classifies power maps: `(z^d, α)` with `α` a root of unity of order `m` is
eventually stable iff every prime divisor of `d` divides `m`; so the conjecture holds for all power
maps `z^d` over all number fields exactly when `d` is a prime power (over ℚ alone, where the only roots of
unity are ±1, it fails exactly for even `d` that is not a power of 2).

## What Lean checks

* `JonesLevyPolyQ`: the special case `K = ℚ`, `φ ∈ ℚ[z]`, `α ∈ ℚ` (then `gₙ = 1`, `fₙ` = n-fold
  composite). Weaker than Conjecture 1.2(1), so its refutation refutes the conjecture. Factors are
  counted as `(normalizedFactors p).card` in `ℚ[X]`.
* `not_periodic`: `(−1)^(6^r) = 1 ≠ −1` for `r ≥ 1`.
* `X_pow_add_one_eq`: `z^N + 1 = ∏_{d ∣ 2N, d ∤ N} Φ_d` (from Mathlib's
  `prod_cyclotomic_eq_X_pow_sub_one`).
* `numFactors_ge`: `n + 1 ≤ #factors(z^(6ⁿ) + 1)`, via irreducibility of `Φ_d` over `ℚ`
  (`cyclotomic.irreducible_rat`) and the `n + 1` divisors `2^{n+1}3^j` of `2·6ⁿ` not dividing `6ⁿ`.
  (Only the lower bound is needed; the count is exactly `n + 1`.)
* `not_jonesLevyPolyQ`.

Independent check: `explorer/eventual-stability/check.py` multiplies out the cyclotomic product for
`n = 1, 2, 3` in exact integer arithmetic.

## Novelty

First formal check we know of (no eventual-stability entry in google-deepmind/formal-conjectures as
of 2026-11-30). The counterexample and the classification are Tucker–Zhu's.
