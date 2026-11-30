# DU-1: Dujella's conjecture on integral points of Diophantine-triple curves is false

**Status:** Lean-checked (`Lab/Dujella/Main.lean`), standard axioms only.

## Statements

For a Diophantine triple `{a, b, c}` (distinct positive integers with `ab+1`, `ac+1`, `bc+1`
squares) let `E : y² = (ax+1)(bx+1)(cx+1)` and `d± = a+b+c+2abc ± 2√((ab+1)(ac+1)(bc+1))`.

* A. Dujella, *Diophantine m-Tuples and Elliptic Curves*, Developments in Math. 79, Springer 2024,
  Conjecture 1.4.5: the only integral `x` on `E` are `0`, `d₋`, `d₊`, and `−1` when `1 ∈ {a,b,c}`.
* A. Dujella, *Open problems on Diophantine m-tuples and elliptic curves* (version 8 Aug 2026),
  Problem 4.8: must every integral point with `x ≠ −1` make `ax+1`, `bx+1`, `cx+1` all squares?

Both statements were first taken as quoted by Jurasić–Jurasić. The in-house audit then checked
Problem 4.8 against Dujella's current open-problems list (open2.pdf, where it is now marked Solved;
the list's family `k ≡ 15 (mod 1150)` is a sub-family of the paper's and contains `k = 15`) and
Conjecture 1.4.5 against the book's Errata page, which gives the same expected set `0, d₋, d₊`.

## Counterexample (not ours)

A. Jurasić and M. Jurasić, arXiv:2608.22635v2 (Sep 2026), Theorem 3.1 and §4: an infinite family
`{5, 115, c_k}`; the least member is `k = 15`, with
`c₁₅ = 19726599787079129775103071759543738099950374011720`,
`x₁₅ = 34307130064485443087135776973119544521652824368`, `y₁₅ = c₁₅x₁₅ + 1`. None of the three
factors is a square, and `d₋ < x₁₅ < d₊`. Dujella's Errata and the updated Problem 4.8 record it.
The paper carries a declaration on its use of generative AI.

## What Lean checks

* `IsDiophantineTriple`, `OnCurve`, `dPlus`/`dMinus` (with `Int.sqrt`), `DujellaConjecture`,
  `Problem48`.
* `triple` (explicit square roots 24, `S₁₅`, `T₁₅`), `onCurve` (exact 97-digit arithmetic),
  `nonsq_a/b/c` (via `r² < n < (r+1)²`), `sqrt_P` (`Int.sqrt` of an explicit square), `between`.
* `not_problem48`, `not_dujellaConjecture`.

Independent check: `explorer/dujella/check.py` recomputes `c₁₅`, `x₁₅` from the Pell recurrence (11).

## Novelty

First formal check we know of (formal-conjectures has only Wikipedia Diophantine-tuple entries).
The counterexample family is Jurasić–Jurasić's.
