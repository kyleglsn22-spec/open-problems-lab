# SQ-1: the perfect-square conjecture in OEIS A320043 is false

**Status:** Lean-checked (`Lab/A320043/Main.lean`), standard axioms only.

## Statement

OEIS A320043 (S. Spezia, 16 Dec 2018), row sums of A322550:
`a(n) = ∑_{k=1}^{n} (n+1−k)²·k / gcd(n+1−k, k)³`, offset 1.
Comment: "Conjecture: a(n) is not a perfect square except for n = 1, 6 and 96."

## Disproof (not ours)

S. Spezia, *Disproof of the Conjecture on Perfect Square Values of A320043*, notes attached to
the OEIS entry (19 and 28 Nov 2026; the note carries a generative-AI disclosure). When
`p = n + 1` is prime every gcd is 1 and `a(p − 1) = p²(p² − 1)/12`, which is a square exactly
when `p² − 12m² = 1`. The Pell solutions with `p` prime start `7, 97, 708158977`
(the note cites Zhu 2011 and Zhang–Ma 2026 for the last; cf. OEIS A277434). With
`p = 708158977`, `m = 204427888`, `a(708158976) = (p·m)² = 144767444036350576²`.

## What Lean checks

* `a` (verbatim, natural-number division, which is exact here) and `SpeziaConjecture`.
* `a_small`: the first OEIS terms `a(1..4) = 1, 6, 13, 50`, `a(6) = 196`, `a(10) = 1210`.
* `sum_id`, `sum_sq`, `sum_cube`, `key_sum`: `12 ∑_{k<p} (p−k)² k = p²(p² − 1)`.
* `a_prime`: for `n + 1` prime, `12·a(n) = (n+1)²((n+1)² − 1)` (all gcds are 1).
* `prime_p` (Mathlib's `norm_num` primality certificate), `pell`, `a_value`, `isSquare_a`,
  `not_speziaConjecture`.

Not checked: whether `708158976` is the least exception beyond 96, or whether composite `n + 1`
can give squares. `explorer/a320043/check.py` recomputes `a(n)` for `n ≤ 1500` (squares only at
1, 6, 96) and checks the closed form at every prime there.

## Novelty

First formal check we know of. The disproof is Spezia's own (the conjecture's author).
