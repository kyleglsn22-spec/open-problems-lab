# OR-1: Ordowski's conjecture on OEIS A371303 is false

**Status:** Lean-checked (`Lab/Ordowski/Main.lean`), standard axioms only.

## Statement

OEIS A371303 (T. Ordowski, 18 March 2024), comment: the numbers `k > 2` such that both
`k − 2^(2^m)` and `k + 2^(2^m)` are prime for every integer `m ≥ 0` with `2^(2^m) < k` are only
`9`, `15` and `195` (A. Eldar: no others below `10^8`).

Note: the sequence's own definition (%N) uses `k > 4` and `m > 0`, which gives a different set; under that
reading `275105655` is simply a term. What is refuted here is the `m ≥ 0` conjecture from the comment.

## Counterexample (not ours)

* `k = 275105655`, first recorded in OEIS A371303 by **Sai Kambampati** (comment dated
  10 September 2026: "275105655 is the smallest counterexample to the finite m >= 0 conjecture").
* T. Newton, zenodo 10.5281/zenodo.24380486 (19 November 2026, unrefereed; no AI-use statement in the source; it does not cite the
  OEIS comment), Theorem 1: the complete list of such `k` below `2^36` is
  `9, 15, 195, 275105655, 679464435, 721661325, 1822218705, 2829889425, 3813106485, 53223748215`.

For `k = 275105655` only `m ≤ 4` matter (`2^32 > k`), and the ten numbers `k ± 2`, `k ± 4`,
`k ± 16`, `k ± 256`, `k ± 65536` are all prime.

## What Lean checks

* `InS`, `OrdowskiConjecture` (`∀ k, InS k ↔ k ∈ {9, 15, 195}`).
* `inS_275105655` (ten primality certificates from Mathlib's `norm_num` prime extension, which
  builds kernel-checked proofs; needs `maxRecDepth` raised) and `not_ordowskiConjecture`.
* `inS_9_15_195`: the three listed members do belong to `S`.

Not checked: minimality of `275105655` and Newton's classification below `2^36` (computer searches).
Independent check: `explorer/ordowski/check.py` (trial division).

## Novelty

Small result: the counterexample is Kambampati's (OEIS) and Newton's. First formal check we know of.
