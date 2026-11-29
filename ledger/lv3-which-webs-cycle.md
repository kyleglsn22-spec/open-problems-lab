---
problem: Which 3-species Lotka–Volterra interaction patterns can oscillate at all?
parent: ledger/lv3-limit-cycles.md
result_id: LV3-B2
lean_statement: none
status: internal audit PASS (3bb3c2a)
numerics: explorer/lv3-limit-cycles/classify.py
---

# LV3-B2: exactly which 3-species webs can cycle

## In one paragraph (ecology)

Take any community of three self-limited species. Each pair either doesn't interact, competes, helps each other
(mutualism), or one eats the other. Up to relabelling there are **30 such webs**. We sort all 30 into two groups,
with proof on both sides.

**12 webs can never oscillate**, whatever the strengths and growth rates:
- every web with no predation and an *even* number of competitive links around the triangle (all mutualists; two
  mutualists that both compete with a third; and every web with a missing link and no predation);
- every web made only of predation links with no loop (food chains, one predator on two prey, two predators on one
  prey).

**The other 18 can oscillate**: some choice of strengths gives a genuine limit cycle. Each one has a computer-certified
example. This includes every triangle that contains a predation link, the all-competitor and odd-competition
triangles, and the four two-link webs that mix predation with competition or mutualism. For example, a predator
eating one of two competitors can cycle.

A one-line rule: **a 3-species web can oscillate exactly when it contains predation and is not a pure predation
chain/tree, or it has no predation and an odd number of competitive links in its triangle.**

## Statement

**Theorem LV3-B2.** Consider `x_i' = x_i (r_i − Σ_j A_ij x_j)`, i = 1, 2, 3, with `A_ii > 0` for every i. The
off-diagonal sign pattern `(sign A_ij)` is fixed, and the magnitudes and the `r_i` are free. Call the pattern
*oscillatory* if some magnitudes and growth rates give a limit cycle in the open orthant. Then a pattern is **not**
oscillatory if and only if

1. it is **balanced**: some `s ∈ {±1}³` has `s_i s_j A_ij ≤ 0` for all `i ≠ j`. For a pattern without predation
   this means an even number of competitive links in the triangle, counting a missing link as breaking the
   triangle. Or
2. it is a **predation forest**: every link is a predation link (`A_ij A_ji < 0`), and there are at most two links.

For the 12 patterns in (1) or (2) there is moreover **no nonconstant periodic orbit at all** for any parameters.
The remaining 18 patterns are oscillatory.

## Proof

**Never side, (1).** This is LV3-B1 ([lv3-balanced-no-cycles.md](lv3-balanced-no-cycles.md), audited). It allows
zero entries. Its hypothesis (S) holds because all `A_jj > 0`.

**Never side, (2).** If there is no interior equilibrium, there is no periodic orbit in the open orthant. Time
averages along a periodic orbit give an interior equilibrium (Hofbauer–Sigmund 1998, §5.2). So let `p ≫ 0` be an
interior equilibrium, with `r = A p`. The links form a forest, so we can choose `d ≫ 0` with
`d_i A_ij = −d_j A_ji` on every link: propagate the positive ratios `d_i / d_j = −A_ji / A_ij` along the tree. With
`V(x) = Σ d_i (x_i − p_i log x_i)` we get

    V' = Σ_i d_i (x_i − p_i)(r − A x)_i = −(x − p)ᵀ D A (x − p) = −Σ_i d_i A_ii (x_i − p_i)²,

because the off-diagonal part of `DA` is antisymmetric. On a periodic orbit V returns to its starting value, so the
integral of V' over one period is 0. Then `x ≡ p`, which is not a nonconstant orbit. (This is Volterra's classical
argument.)

**Can side.** For each of the 18 remaining patterns, `classify.py` points to a certificate checked by `cert.py`.
Each certificate is a rigorous ball-arithmetic Krawczyk proof of a weak focus of order `k ≥ 1`. The proof holds on
a box in which every entry keeps the pattern's sign. A weak focus of order k with the certified rank condition
unfolds to k small limit cycles in nearby systems of the same sign pattern (README, "How small limit cycles are
counted"). In particular there is at least one limit cycle. Five of the certificates are new in this PR:

| Pattern | Certificate | L1 |
| --- | --- | --- |
| `tri07`: 1 eats 2; 1, 3 compete; 2 eats 3 | `certs/witness/tri07_order1.json` | −3.4967 |
| path: 1, 3 compete; 3 eats 2 | `certs/witness/path_C_eats_order1.json` | −7696.5 |
| path: 1, 3 compete; 2 eats 3 | `certs/witness/path_C_eaten_order1.json` | −7754.3 |
| path: 1, 3 mutualists; 3 eats 2 | `certs/witness/path_M_eats_order1.json` | −6631.2 |
| path: 1, 3 mutualists; 2 eats 3 | `certs/witness/path_M_eaten_order1.json` | −6575.3 |

Each new certificate is an order-1 point: a Hopf point with transversality certified, `S > 0`, and `L1 ≠ 0`. A
negative L1 means a supercritical Hopf bifurcation, so the cycle born there is stable and observable in
simulations. The other 13 patterns reuse the lab's existing audited certificates (tri02–tri06, tri08, tri10–tri15,
and arXiv:2611.29524's competitive point for tri00).

**Completeness.** `classify.py` enumerates all `5³ = 125` labelled patterns (none, C, M, P→, P← on each pair) and
reduces them modulo the 6 relabellings, which leaves 30 classes. Every class falls under exactly one of (1), (2) or
the can side, and every can-side class has a certificate that re-certifies. ∎

## Output of `python3 classify.py --recert` (30 s)

    30 patterns: 12 never cycle, 18 can cycle, 0 without a valid certificate
    CLASSIFICATION COMPLETE

The full table is printed by the script. The 12 never-cycle patterns are:
- the empty web;
- each single link: C, M, P;
- the paths MM, CM, CC;
- the predation paths: a chain, one predator on two prey, two predators on one prey;
- the balanced triangles tri09 (MMM) and tri01 (MCC).

## Two-link webs: how many cycles (LV3-P1, LV3-P2)

The four two-link webs that can cycle have only 6 free entries, which is 5 on the Hopf surface. They are the
simplest webs that oscillate. Helper chunks #440–443 (parent #439) search them.

**LV3-P1.** In `path_M_eats` (1 and 2 are mutualists; 2 eats 3; all self-limited) there is a weak focus of
**order 5**, so **5 small limit cycles** occur in a web with only two links. Certificate:
`certs/path_M_eats_order5.json`. Running `cert.py --rad 30 --prec 600` gives `certified: true` with
L5 = −0.0112606216 ± 2e−12. The result is the same at rad 40, prec 900. Growth rates are −4.03, −15.4 and +30.8:
both mutualists are obligate, and the prey grows fast on its own. Entries range from 0.09 to 31. Found by a
helper search (#442, seed 3, start 3).

**LV3-P2.** In `path_C_eats` (1 and 2 compete; 2 eats 3; all self-limited) there is also a weak focus of
**order 5**, so **5 small limit cycles**: a predator that competes with another species. Certificate:
`certs/path_C_eats_order5.json`. `cert.py --rad 30 --prec 600` gives `certified: true` with
L5 = −1.150505727e13 ± 3e3 (large only because of the normalisation; the sign is what matters). The result is the
same at rad 40, prec 900. All growth rates are positive (1.15, 20.2, 0.85), and entries range from 0.15 to 20.6.
Found by a helper search (#440, seed 3, start 88; logs `logs/path_C_eats_s1..s4.jsonl`, PR 316). The same 400
starts gave six more order-5 points, and all seven re-certify at rad 30, prec 600:

| seed, start | L5 | entries |
| --- | --- | --- |
| s1, 26 | −6737.67 | 0.20 to 293 |
| s1, 37 | −10077.1 | 0.20 to 265 |
| s2, 81 | −5748.29 | 0.20 to 307 |
| s3, 88 | −1.15e13 | 0.15 to 20.6 (filed) |
| s4, 25 | −2914.61 | 0.20 to 385 |
| s4, 70 | −3350.84 | 0.20 to 365 |
| s4, 73 | −718.193 | 0.21 to 774 |

All seven have L5 < 0, and none of the 400 starts reached order 6.

With 5 parameters on the Hopf surface, this certification method cannot certify more than order 6 here. This
says nothing about non-generic weak foci, so it is not a ceiling. That is why the ceiling attempt moved to the predation loop
(`lv3-tri15-ceiling.md`).

## Where this sits

- Hopf-type questions for sign patterns ("which sign patterns allow purely imaginary eigenvalues") have a matrix
  literature. Examples are Eschenbach–Johnson, and work on potentially stable and potentially nilpotent patterns.
  That literature answers the *local* question only.
- The never side here is *global*: no periodic orbit of any size. It rests on LV3-B1, which may be folklore.
- **Novelty: not established.** We found no paper that states this 30-pattern dichotomy. An expert may know one.
- This is **not** a bound on how many cycles an oscillatory web can have. That question stays open for every
  oscillatory pattern; no proved ceiling is known even for three competitors.

## References

- J. Hofbauer, K. Sigmund, *Evolutionary Games and Population Dynamics*, Cambridge (1998).
- V. Volterra, *Leçons sur la théorie mathématique de la lutte pour la vie* (1931).
- LV3-B1 and the certificates: `ledger/lv3-balanced-no-cycles.md`, `explorer/lv3-limit-cycles/cert.py`.
