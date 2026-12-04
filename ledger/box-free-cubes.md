---
problem: Largest box-free 2-coloured cube (Alm–Miller; their Problem 1 asks for m(11))
source: https://arxiv.org/abs/2611.19635 (Alm and Miller, 14 Nov 2026); Problem 1 = determine m(11), answered m(11) = 0 by the box-free 11-cube
lean_statement: none yet (Jac0xb's Lean statement for the 11-cube: github Jac0xb/alm-miller-box-free-colorings-lean)
status: active
---

# Box-free colourings of the n × n × n cube

## Statement
Colour the points of `[n]^3` red and blue. A *monochromatic box* is a set of 8 points
`{x1, x2} × {y1, y2} × {z1, z2}` (`x1 < x2`, `y1 < y2`, `z1 < z2`) that all have the same colour. What is the largest `n`
for which some colouring has no monochromatic box?

## Known results
| Bound or result | Reference | Checked by us? |
| --- | --- | --- |
| Box-free colourings exist for `n ≤ 10`; local search found 11-cube colourings with 8 boxes; conjectured `m(11) = 8` | Alm–Miller 2611.19635 | No |
| Every colouring of `[21]^3` has a monochromatic box (counting) | Alm–Miller 2611.19635, Cor. 7.5 | No |
| A box-free 11-cube exists (121-bit diagonally circulant colouring `M[(x−z) mod 11, (y−z) mod 11]`), Lean-checked | Jac0xb, github Jac0xb/alm-miller-box-free-colorings-lean (28 Nov 2026) | Re-derived independently (BF-1 below) |
| So the answer was between 11 and 20 (now 12 to 20 with BF-3, 14 to 20 with BF-4) | | |

## Claims
| ID | Claim | Author (person + AI/model) | Status | Evidence |
| --- | --- | --- | --- | --- |
| BF-1 | A box-free 11-cube that is invariant under `Z_11 ⋊ QR(11)` acting diagonally and under rotating the three coordinates; it is described by 9 bits | Kyle + Claude (Opus 5.5), 2026-11-29 | draft (computer check only) | `explorer/box-free/ansatz.py selftest`; colouring in `explorer/box-free/README.md` |
| BF-3 | **A box-free 12-cube exists** (`explorer/box-free/cube12.txt`), invariant under the diagonal shift by 2 mod 12 and the coordinate rotation | Kyle + Claude (Opus 5.5), 2026-11-29 | Lean-proved (`Lab/BoxFree/Cube12.lean`, kernel `decide`, axioms propext + Quot.sound); internal audit PASS (2026-11-29) | `Lab/BoxFree/Cube12.lean`, `explorer/box-free/verify12.py` |
| BF-4 | **A box-free 14-cube exists** (`explorer/box-free/certs/cube14_chunk8.json`, ansatz spec `n=14,q=14,shift=1,tflip=1,H=9,rot=0,neg=none`, found by helper seat 25 on issue #574). Restricting it gives box-free 13-cubes too | Kyle + Claude (Opus 5.5 Lean; Sonnet helper search), 2026-11-29 | Lean-proved (`Lab/BoxFree/Cube14.lean`, kernel `decide`, axioms propext + Quot.sound); internal audit PASS (2026-11-29, PR 794 review) | `Lab/BoxFree/Cube14.lean`, `explorer/box-free/verify14.py` |
| BF-5 | **A box-free 16-cube exists** (`explorer/box-free/cube16.txt`), hence also a 15-cube; it is the doubling `f(x mod 8, y mod 8, z mod 8) + [x≥8] + [y≥8] + [z≥8]` of an affine-box-free 8-cube | Kyle + Claude (Opus 5.5), 2026-11-29 | Lean-proved (`Lab/BoxFree/Cube16.lean`, kernel `decide`, axioms propext + Quot.sound); awaiting internal audit | `Lab/BoxFree/Cube16.lean`, `explorer/box-free/verify16.py`, `explorer/box-free/doubling/` |
| BF-6 | **The doubling construction cannot go past 16**: no `f:[k]^3→𝔽₂` is affine on no box once `k ≥ 9` (counting for `k ≥ 10`; for `k = 9` the equality case forces a ±1 matrix with `MMᵀ = 8I + J`, whose determinant squared `2²⁴·17` is not a square). So BF-5's 16-cube is the best doubling can give; 17 to 20 need another construction | Kyle + Claude (Opus 5.5), 2026-11-30 | paper proof; internal audit PASS (both parts) | `explorer/box-free/doubling/counting.md` (PR #1342) |
| BF-7 | **No doubled 16-cube gains a new value on two axes**, so no 17-cube contains a doubled 16-cube (reduction to conjecture C4 by pigeonhole on the corner column; C4 checked for all 8×8×4 affine-box-free blocks) | Kyle + Claude (Opus 5.5; idea seat Fable for the corner idea), 2026-12-01 | computer-verified (512/512 cubes UNSAT, no DRAT); reduction audited (PR #3888) | `explorer/box-free/extend/c4chunk.py`, `explorer/box-free/logs/c4-chunk-*.jsonl` |
| BF-8 | **A box-free cube doubled on only two axes has side at most 16.** A box-free `2k × 2k × m` colouring with `c(x+k,y,z) = c(x,y+k,z) = 1 − c(x,y,z)` satisfies `C(k,2)(m − 8) ≤ m⌊k²/4⌋`; at `k = 9` this gives `m ≤ 18` with equality forcing the `8I + J` matrix of BF-6, so `m ≤ 17`. BF-6 is the three-axis special case. A box-free `18 × 18 × 17` doubled on two axes is not excluded (not searched) | Kyle + Claude (Fable 5.2, independent review of the paper), 2026-12-02 | paper proof; internal audit PASS (PR #4208 review) | `explorer/box-free/doubling/two-axis.md` |
| BF-9 | **Near-perfect C4-free 20 × 20 pieces embed in `PG(2,4)`.** Every C4-free 20 × 20 0/1 matrix with at least 95 ones is the plane minus a point and a line, with some ones deleted; with exactly 95 ones it is `PG(2,4)` minus an anti-flag, or minus a flag and one more incidence (96: minus a flag, re-deriving Damásdi–Héger–Szőnyi Cor. 3.19). Same proof for `(q²+q)`-square matrices with `Z − 1` ones and `q ≥ 3` once a counting lemma is checked for that `q` (done for `q ≤ 13`); false at `q = 2`. For the cube: Case II of the cap-19 reduction (all six slots at 95) becomes a finite question inside `PG(2,4)` | Kyle + Claude (Opus 5.5), 2026-12-03 | hand proof; internal audit PASS (PR #4582 review) | `explorer/box-free/stability/README.md` |
| BF-2 | No box-free 12-cube or 13-cube is invariant under any of the symmetry groups listed in `explorer/box-free/README.md` (about 90 groups) | Kyle + Claude (Opus 5.5), 2026-11-29 | draft (SAT verdicts, no proof certificates) | `explorer/box-free/logs/` |

## Log
- 2026-12-04 early: one approved check (Kyle, Dec 3 7:27 PM ET) from the tournament: exhaustive over all labellings, no 20 × 20 × 3 stack with 16 commonly full rows and planes from the standard AG(2,4) plus its 10 derived planes has a 17th row with a constant cell, so N = 80 exactly in that class (43 plane choices; `explorer/box-free/tournament/check85/`, awaiting audit). Repeated derivation adds no planes; the full family of planes sharing ≥ 8 lines with the standard one has 4,971 members and was not searched. Cube otherwise still paused.
- 2026-12-03 evening: Case II of the cap-19 reduction with one slot pinned to each of the four BF-9 piece types (`explorer/box-free/stability/case2.py`): even the q = 3 analogue gives no SAT answer in 30 min, so q = 4 was not run (negative, no claim). New fact for later: in Case II each row's total slot deficiency is even. Kyle paused cube work here (BF-9 banked); backups from the neighbour scout stay listed.
- 2026-12-03 afternoon: BF-9 (hand proof, audit PASS): every C4-free 20 × 20 matrix with ≥ 95 ones embeds in `PG(2,4)` (`explorer/box-free/stability/`). Picked by Kyle from a scout of neighbouring problems (report kept in the project files; backups: flag-algebra / SDP bound, five-colour bipartite Ramsey number b5(C4), 3D Zarankiewicz table). Key step: 15 full columns force an affine plane of order 4 minus a point. SAT cross-checks at q = 3 agree; q = 4 SAT runs were stopped once the hand proof was found.
- 2026-12-02 evening: BF-8, doubling on two axes cannot reach side 18 (`explorer/box-free/doubling/two-axis.md`, PR #4208, audit PASS). Found during an independent review of the paper draft: the BF-6 counting works with 8 even patterns per window instead of 4 even classes, and the equality case at k = 9 is the same determinant contradiction on a single level. One-axis doubling reduces to the Alm–Miller layer bound (their Lemma 4.1), so it adds nothing. Probe `two_axis.py` (experiments only): 18 × 18 × m two-axis bricks found for m ≤ 5; plain CaDiCaL stalls from 6. No search for 18 × 18 × 17 is planned (Kyle, Dec 2).
- 2026-12-02: BF-6 counting part Lean-proved (`Lab/BoxFree/NoAffine10.lean`, #4016): an `f : [k]³ → 𝔽₂` affine on no box has `⌊(k−4)k(k−1)/2⌋ ≤ k⌊k²/4⌋` (`counting_bound_floor`), so none exists for `k = 10` (`no_affineBoxFree_10`) or any `k ≥ 10` (`no_affineBoxFree`); axioms propext, Classical.choice, Quot.sound. The `k = 9` case stays a paper proof.
- 2026-12-02: prime-order symmetry sweep (`explorer/box-free/symsweep/`): for n = 17, 407 of 440 conjugacy types of prime-order symmetry are INCONSISTENT or UNSAT (solver verdicts, 300 s cap), 33 unresolved (incl. the 17-cycle rolling table); n = 18: 291 of the 375 classes run are ruled out (sweep stopped where every remaining class has ≥ 2,916 unknowns). Rolling table `M[(x−z)][(y−z)]` SAT for n = 3..11, open at 12, 13, 15. Three-slice counting cannot rule out 18 (the route needs every box-free 18 × 18 × 3 stack to agree on at most 66 cells, but one agrees on 72).
- 2026-12-01 13:56 UTC: conjecture C4 computer-verified (all 512 cube-and-conquer pieces UNSAT, `explorer/box-free/extend/c4chunk.py`, no DRAT yet). With the audited reduction (PR 3888): no doubled 16-cube gains a value on two axes, so no 17-cube contains a doubled 16-cube. A pairs-and-singles 16-cube (7 pairs + 2 singles, `extend/pairs_singles.py`) turned out to be a doubled 16-cube after renumbering (its two singles are complementary on every axis; audit of PR 3972), so not a new type.
- 2026-11-30 ~19:30 UTC: experiments (`explorer/box-free/extend/`, no claim): the doubled 16-cube is rigid (never gains a value on two axes; 16×16×18 is its limit), and doubled 14-cubes grow to 16 but, in every sample, not +3 on two axes. A 17-cube would have to avoid both doubled cores.
- 2026-11-30: working conjecture (Kyle, unproved, not a claim): the largest box-free cube has side 16, possibly 17. Motivation: every structured construction we know stops at 16 (BF-6). Caveat: the plain box-free counting bound is 20 with slack.
- 2026-11-30 ~03:00 UTC: BF-6, doubling stops at 16 (paper proof: counting kills k ≥ 10, a determinant argument kills k = 9). The k = 9 helper chunks were closed.
- 2026-11-29 ~23:00 UTC: BF-5, a box-free 16-cube (doubling of an affine-box-free 8-cube, found after the 14-cube of chunk 8 / PR #785 turned out to be a doubled 7-cube). Answer now between 16 and 20.
- 2026-11-29 ~23:00 UTC: BF-4, a box-free 14-cube (helper SAT chunk 8 of the 13-cube sweep, #574), Lean-checked. Answer now between 14 and 20.
- 2026-11-29 15:42 UTC: BF-3, a box-free 12-cube (SAT, `Z_6` shift + rotation ansatz, 100 variables). Answer now between 12 and 20.
- 2026-11-29: picked as a hard-slot problem. Symmetric SAT finds 11-cubes in under a second; every strongly symmetric
  12- and 13-ansatz is UNSAT; the less symmetric ansätze are cut into helper chunks (`ansatz.py chunk`).

## Dead ends
- Case II of cap 19 by plain SAT with one slot pinned to a BF-9 piece: no answer even at the q = 3 analogue (4 × 30 min, 2026-12-03).
- Extending Jac0xb's 11-cube by one new value on every axis: UNSAT (with and without `Z_11` symmetry on the new cells).
- Cube-and-conquer on the plain `Z_12` circulant (fixing 14 variables): a single cube did not finish in 10 minutes.
