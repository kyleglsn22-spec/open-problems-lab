# Box-free 2-colourings of the cube: a 16-cube, why doubling stops there, and what a 17-cube would need

**Draft, all six parts.** Author: Christopher Gilson (with AI assistance, see Acknowledgements).
Status: no outside expert has reviewed this yet. Every computational claim links to a script and a log in this
repository. Statements marked *proved* have a written proof that passed our in-house audit. Statements marked
*computer-verified* rest on SAT-solver verdicts or Lean kernel checks, as stated. Statements marked *pending*
or *conjecture* are not established. Work is ongoing and some numbers may change.

---

## 1. Background

### 1.1 The problem

Colour every point of the grid `[n]^3 = {0,…,n−1}^3` red or blue. A **box** is a set of eight points
`{x₁,x₂} × {y₁,y₂} × {z₁,z₂}` with `x₁ < x₂`, `y₁ < y₂`, `z₁ < z₂`. It is **monochromatic** if all eight points have
the same colour. A colouring is **box-free** if it has no monochromatic box. Write `N` for the largest `n` such that
a box-free colouring of `[n]^3` exists. (Restricting a box-free colouring to a sub-grid keeps it box-free, so
box-free colourings exist for every `n ≤ N` and for no `n > N`.)

This is the three-dimensional version of the classical grid-colouring question: the largest `n × n` grid that can be
2-coloured with no monochromatic rectangle is `4 × 4`.

### 1.2 What was known

Alm and Miller [AM] introduced the question, found box-free colourings for every `n ≤ 10`, and showed by a counting
argument that every colouring of `[21]^3` has a monochromatic box, so `N ≤ 20`. Their Problem 1 asks for `m(11)`, the
least number of monochromatic boxes in a colouring of `[11]^3`. Their local search reached colourings with 8 boxes,
and they conjectured `m(11) = 8`.

A box-free 11-cube was then posted publicly with a Lean proof [J]. It is diagonally circulant:
`colour(x,y,z) = M[(x − z) mod 11][(y − z) mod 11]` for an `11 × 11` table `M`. So `m(11) = 0`, which answers
Problem 1, refutes the conjecture, and gives `N ≥ 11`. **That 11-cube is not ours.** We later found an 11-cube
with extra symmetry (9 bits) independently (§2.1), after [J] was public.

### 1.3 Why the ceiling is 20

We re-derived the bound of [AM] in a form that shows where 20 comes from (notes:
`explorer/box-free/upper/README.md`).

Fix two z-levels `i < j` and a colour `γ`. The **slot matrix** `S(i,j,γ)` is the `n × n` 0/1 matrix with a 1 at
`(x,y)` when both `(x,y,i)` and `(x,y,j)` have colour `γ`. A monochromatic box with z-levels `{i,j}` is exactly a
`2 × 2` all-ones submatrix of some `S(i,j,γ)`. So a colouring is box-free if and only if every slot matrix has no
`2 × 2` all-ones submatrix. Then each slot matrix has at most `z(n)` ones, where `z(n)` is the Zarankiewicz number
(the most ones in an `n × n` 0/1 matrix with no `2 × 2` all-ones submatrix).

Count all the ones in all `2·C(n,2)` slot matrices line by line. A vertical line `(x,y,·)` with `r` red points
contributes `C(r,2) + C(n−r,2)` ones, which is at least `q(n) = min_r [C(r,2) + C(n−r,2)]`. So a box-free colouring
needs

  `n² · q(n)  ≤  2 · C(n,2) · z(n)`.

| n | needed `n²q(n)` | allowed `2C(n,2)z(n)` | z(n) | slack (share of allowed) |
| --- | --- | --- | --- | --- |
| 16 | 14,336 | 16,080 | 67 | 10.8% |
| 19 | 29,241 | 30,096 | 88 | 2.8% |
| 20 | 36,000 | 36,480 | 96 | 1.3% |
| 21 | 44,100 | 44,100 | 105 | 0 |

At `n = 21` the inequality is an equality, so every slot matrix must have exactly `z(21) = 105` ones. The only such
matrices are incidence matrices of a projective plane of order 4 (21 points, 21 lines, 5 points on each line).
Equality also forces every line to have 10 or 11 red points. Then every pair of z-levels agrees in exactly 210 of
the 441 positions, so `w_i + w_j = 441` for all `i ≠ j`, where `w_i` is the number of red points on level `i`.
Adding this for three levels gives `2(w_i + w_j + w_l) = 1323`, which is odd. This contradiction is the parity step
of [AM]. **In short: 20 is the ceiling because 21 is exactly the size at which every pair of levels would have to be
a perfect projective plane, and parity forbids that.**

At 20 there is about 1.3% slack, so the counting bound alone cannot decide whether `N` is 20 or smaller. Lowering the
ceiling to 19 would need a statement about three levels at once, namely that three near-perfect configurations cannot
share a large common core. We reduced this to a concrete inequality (`S₃(20) ≤ 568`) but could not prove it
(same notes).

---

## 2. Constructions: from 11 to 16

All the colourings below are stored in the repository and were checked by brute force over every box. The 12-, 14-
and 16-cubes are also checked in Lean (kernel evaluation, standard axioms only).

### 2.1 Symmetric colourings: 11 and 12 (ours: BF-1, BF-3)

A SAT solver cannot search `2^(n³)` colourings directly, so we imposed symmetry: we required the colouring to stay the
same under a group of moves on the grid, which reduces the number of unknowns to the number of orbits.

- **11-cube (BF-1).** We found an 11-cube that is unchanged under `x ↦ x + 1` and `x ↦ u·x` (`u` a non-zero square
  mod 11), applied to all three coordinates at once, and under the rotation `(x,y,z) ↦ (y,z,x)`. It is described by
  9 bits. Like [J], it has the form `M[(x − z) mod 11][(y − z) mod 11]`. (`explorer/box-free/ansatz.py selftest`.)
- **12-cube (BF-3).** To our knowledge this is the first explicit, verified box-free 12-cube (earlier literature on related grid problems should be checked before submission). It is invariant under the diagonal shift `(x,y,z) ↦ (x+2, y+2, z+2)
  mod 12` and the rotation, which leaves 100 unknown bits; CaDiCaL solves it in about 35 s. Lean:
  `Lab/BoxFree/Cube12.lean`.

This family runs out quickly: every strongly symmetric design we tried at 12 and 13 (about 90 symmetry groups) is
unsatisfiable (`explorer/box-free/logs/`, solver verdicts without certificates).

### 2.2 A 14-cube, and how doubling was found (BF-4)

A helper search in the 13-cube sweep (issue #574, chunk 8) asked for a 14-cube with a weaker symmetry: a diagonal
shift mod 14 that also swaps the colours, together with a multiplier. It found one (`certs/cube14_chunk8.json`;
Lean: `Lab/BoxFree/Cube14.lean`).

When we inspected it, its symmetry group had order 168, four times the 42 we had imposed. The extra symmetry was
this: **shifting by 7 along any single axis swaps every colour**, `c(x+7, y, z) = 1 − c(x, y, z)`, and the same in
`y` and `z`. In other words, the 14-cube is built from a 7-cube by a doubling rule. The solver was not asked for this
structure; it is simply how the solution came out. That observation is the source of everything in §2.3–§4.

### 2.3 The doubling rule

Call `f : [k]^3 → {0,1}` **affine on a box** if its eight values on that box have the form
`a + b·i + c·j + d·l (mod 2)`, where `i, j, l ∈ {0,1}` index the two choices in each coordinate. Monochromatic boxes
are the special case `b = c = d = 0`, so "affine on no box" is a stronger condition than box-free. Each box forbids
16 of the 256 possible patterns instead of 2.

**Doubling lemma.** If `f` is affine on no box of `[k]^3`, then

  `c(x,y,z) = f(x mod k, y mod k, z mod k) + [x ≥ k] + [y ≥ k] + [z ≥ k]  (mod 2)`

is a box-free colouring of `[2k]^3`.

*Proof.* Take a box in `[2k]^3`. If its two x-values are congruent mod `k`, its two x-faces have the same `f`-values
and opposite `[x ≥ k]`, so they are complementary and the box is not monochromatic; the same holds for `y` and `z`.
Otherwise the residues are distinct in every coordinate and span a box of `[k]^3`. If the big box were monochromatic
of colour `b`, then `f` would equal `b + [x ≥ k] + [y ≥ k] + [z ≥ k]` on the small box, which is affine. ∎

The converse also holds: as the choice of halves varies, all 16 affine patterns occur, so the doubled cube is
box-free exactly when `f` is affine on no box.

### 2.4 The 16-cube (BF-5)

An `8 × 8 × 8` array affine on no box exists. SAT finds one in 0.1 s under a diagonal shift by 2
(`explorer/box-free/doubling/f8.json`), and there is also a closed formula over the field with 8 elements:
`f(x,y,z) = Tr((y − x)/(z − x))` when `x, y, z` are distinct, with fixed values on the diagonals (`trace.py`, PR 985).
Doubling it gives a **box-free 16-cube** (`explorer/box-free/cube16.txt`, Lean: `Lab/BoxFree/Cube16.lean`), and
restricting gives a 15-cube. So **`16 ≤ N ≤ 20`**.

The 16-cube is perfectly balanced: every line has exactly 8 red points, so its slot-matrix total is the minimum
`14,336` from §1.3. Its largest slot matrix has 64 ones against `z(16) = 67`, and the average slot uses 89% of
`z(16)`. The counting bound would require an average of 91.9% at 17, 94.1% at 18, 97.2% at 19 and 98.7% at 20
(`explorer/box-free/extend/balance.py`).

---

## 3. Pairs and singles, and growing cores

### 3.1 The pairs-and-singles family

Doubling pairs up the `2k` values on each axis into `k` pairs `{r, r+k}`. Stepping to the other member of a pair
flips the colour, and the colour otherwise depends only on which pair each coordinate is in. A natural extension
leaves some values **single**: split each axis into `p` pairs and `s` singles (`n = 2p + s`). Each coordinate then has
a *label*: a pair index or a single. The colour is a table `T` of the three labels, plus one flip for every
coordinate that is the second member of its pair:

  `c(x,y,z) = T(label(x), label(y), label(z)) + [x is a second member] + [y is a second member] + [z is a second member]  (mod 2)`.

- Doubling is the case `s = 0`.
- An arbitrary colouring is the case `p = 0` (every value single, `T` = the colouring itself).

So every colouring sits somewhere on this scale, and the number of pairs measures how much doubling structure it has.

### 3.2 Seven pairs and two singles gives a doubled cube again

With `p = 7` and `s = 2`, SAT finds a table `T` (729 unknown values instead of 4,096) in 14 s, giving a box-free
16-cube (`explorer/box-free/extend/cube16_pairs7_singles2.txt`, `pairs_singles.py 7 2`; 0 monochromatic boxes by
brute force). Its 14 × 14 × 14 core is a doubled 7-cube. **But it is not a new kind of 16-cube:** on every axis the
two single slices turn out to be complementary to each other, so each axis splits into 8 complementary pairs, and
after renumbering the cube is a doubled 8-block (the 8-block has no affine box). The solver re-found the doubled type
of §2.4 by itself. Whether `p = 7, s = 2` always forces this is open: asking for the two singles *not* to be
complementary on one axis did not finish in 25 minutes, against 14 s without that condition. The genuinely
non-doubled 16-cubes we know come from growing cores (§3.3).

### 3.3 Growing doubled cores freely

We also asked whether a doubled cube can be the *core* of a larger colouring with entirely free new slices
(`explorer/box-free/extend/README.md`; sampled SAT verdicts):

| core | new slices (x, y, z) | result | gives |
| --- | --- | --- | --- |
| doubled 16 (ours + 30 random 8-blocks) | (1,1,0) | unsatisfiable every time | none |
| doubled 16 | (2,0,0) | satisfiable | 16 × 16 × 18 |
| doubled 14 | (2,2,2) | satisfiable | a 16-cube that is not doubled |
| doubled 14 | (3,3,0), (3,3,2), (3,3,3) | unsatisfiable (3 samples each) | none |
| doubled 12 | (4,4,4) | satisfiable | another non-doubled 16-cube |
| doubled 12 | (5,5,5) | unsatisfiable (1 sample; a second did not finish in 28 min) | none |
| doubled 10 | (6,6,6) | unsatisfiable (1 sample) | none |

Every route reaches 16, and none reached a 17-cube; doubled 14 does reach the boxes `17 × 16 × 16` and
`18 × 16 × 16` with `(3,2,2)` and `(4,2,2)`, but never `+3` on two axes. Free new slices include every possible formula for them, so these
negative results also cover pairs-and-singles tables built on those cores (for the sampled cores).

---

## 4. Why doubling stops at 16

### 4.1 No affine-box-free block larger than 8 (BF-6, proved, audited)

**Theorem.** There is no `f : [k]^3 → {0,1}` that is affine on no box when `k ≥ 9`. So the doubling lemma gives
box-free cubes of side at most 16.

*Counting (`k ≥ 10`).* Fix a rectangle `R = {y₁,y₂} × {z₁,z₂}` and look at the 4-bit pattern `f(x,·,·)|_R` on each
layer `x`. If two layers have patterns that differ by a constant and the first has even weight, `f` is affine on that
box. So for each `R`, at most 4 layers have even weight on `R`, and at least `k − 4` are odd. Within a single layer,
the number of odd rectangles is at most `C(k,2) · ⌊k²/4⌋`: for two rows differing in `w` places, only `w(k − w)`
column pairs give odd weight. Counting (layer, odd rectangle) pairs in two ways gives `⌊k²/4⌋ ≥ (k − 4)(k − 1)/2`,
which fails for every `k ≥ 10`.

*Determinant (`k = 9`).* At `k = 9` the inequality is tight, which forces every two rows of every layer to differ in
exactly 4 or 5 places. After flipping the signs of some rows, the `±1` version `M'` of a layer satisfies
`M'M'ᵀ = 8I + J`, whose determinant squared would be `2²⁴ · 17`. That is not a perfect square, but `det M'` is an
integer. (This is the equality case of Barba's bound.) ∎

Full proof: `explorer/box-free/doubling/counting.md` (PR 1342, audit pass).

### 4.2 Doubled 16-cubes cannot grow (C4: computer-verified)

BF-6 rules out bigger doubled cubes. A 17-cube could still contain a doubled 16-cube plus one extra slice per axis.
We are closing that gap too.

**Reduction.** Suppose a doubled 16-cube gains one new x-value and one new y-value. Let `K(z)` be the colour of the
corner cell (new x, new y, z). Boxes through the corner on two levels with `K(z₁) ≠ K(z₂)` are never monochromatic,
so all the pressure comes from levels where `K` has one colour. Choose one level from each of any 7 of the 8 residue
classes of `z`. Two colours on 7 corner cells put 4 of them in one colour. On those 4 levels the cube has the form
`g(x mod 8, y mod 8, z) + [x ≥ 8] + [y ≥ 8]` with `g` affine on no box, since adding a function of `z` alone keeps a
block affine-box-free.

**Conjecture C4.** For every `g : [8] × [8] × [4] → {0,1}` that is affine on no box, the `16 × 16 × 4` colouring
above has no extension by a new x-value and a new y-value with constant corner `K`.

C4 together with the reduction gives: **no doubled 16-cube can gain a slice on two axes, so no 17-cube contains a
doubled 16-cube.** (The reduction is audited, PR 3888.)

*Evidence.* C4 held in 140 of 140 sampled tests (our block and 20 random blocks). With 3 levels instead of 4 the
extension existed in every test (some block extends, `joint3.py 3`, and 40 of 40 samples on our cube, `perf.py 3`),
so 4 appears to be the threshold.

*Status: computer-verified (SAT verdicts, no proof certificates).* `explorer/box-free/extend/c4chunk.py` splits the
full check into 512 pieces, using sound symmetry breaking (per-residue slice swaps, then double-lex order). **All 512
pieces are unsatisfiable** (CaDiCaL 1.5.3 via PySAT; about 33 CPU-hours in total, the hardest piece 2.8 hours;
logs: `explorer/box-free/logs/c4-chunk-*.jsonl`). So C4 holds, and with the reduction: **no doubled 16-cube can
gain a slice on two axes, and no 17-cube contains a doubled 16-cube.** An independent re-check with proof
certificates (DRAT) would make this airtight and is planned.

---

## 5. What a 17-cube would need, and the searches that found none

Nothing in this section is a proof that no 17-cube exists. It records what we know about where a 17-cube could
hide, and the searches and routes that came up empty, so that the next attempt does not repeat them.

### 5.1 It cannot contain a doubled 16-cube

By §4.2 (computer-verified), no 17-cube contains a doubled 16-cube. So every 16-cube inside a 17-cube is one of the
genuinely non-doubled kind (§3.3), and those are themselves rare and stiff in our samples.

### 5.2 It has almost no room for symmetry (computer-verified, with a time cap)

A symmetry of a colouring is a permutation of each axis, possibly combined with swapping axes and with swapping the
two colours, that maps the colouring to itself. Any non-trivial symmetry has a power of prime order, so it suffices
to rule out symmetries of prime order. We listed every conjugacy type of prime-order symmetry for side 17, added
"this map is a symmetry" to the box-free constraints, and asked a SAT solver (`explorer/box-free/symsweep/`,
PRs 4045, 4046). Of the 440 types, 174 are *inconsistent* (a colour-swapping symmetry would have to fix a cell)
and 233 were *unsatisfiable* within a 300-second cap. **The other 33 types are unresolved**, including the 17-cycle
acting diagonally (the "rolling table" below), so "every 17-cube is asymmetric" remains a goal, not a theorem.
At side 18 the sweep ruled out 291 of the 375 types it ran and stopped where every remaining type leaves at least
2,916 unknown cells.

### 5.3 The rolling table

The 11-cube of [J] has the form `c(x,y,z) = M[(x − z) mod 11][(y − z) mod 11]` for an `11 × 11` table `M`. This
ansatz is satisfiable instantly for every side from 3 to 11; at 12 there was no answer within 5 minutes, and at 13
and 15 none within 2 hours (twice each; `symsweep/README.md`). Sides 14 and 16 were not tried. At 17 we split the search by fixing the first row of `M` to one representative of each orbit under the
affine maps `b ↦ ub + s` of `Z/17` and colour swap (261 orbits, checked independently by Burnside counting) and ran
each piece for one hour on helper seats (`explorer/box-free/rolltable/`, PR 4057, logs `logs/rt17-*.jsonl`). At the
time of writing, 248 of the 261 pieces have finished, and every one reached the cap without an answer. **No rolling-table 17-cube was
found, and none was ruled out.**

### 5.4 Routes that cannot work as stated

- *Geometry (pending: no script or log in the repository yet).* In our samples, C4-free `17 × 17` patterns embedded
  in `PG(2,4)` only at 72 to 74 ones, while a 17-cube needs an average slot size of only 68. If that holds, the plane
  structure sits too far above what a 17-cube requires to constrain it.
- *Small stacks of slices.* The counting bound of §1.3 can be strengthened by asking how well three slices can do
  at once. At side 18 a box-free `18 × 18 × 3` stack has 72 constant cells, more than the 66 such an argument would
  need to exclude (witness and independent checker: `explorer/box-free/upper/stack18/`). At side 17 the counting
  bound has more slack still: a 17-cube needs average slot size 68, which is 92% of `z(17) = 74`, while our 16-cubes
  already average about 89% of `z(16) = 67` (largest slot 96%). So small stacks are unlikely to exclude 17.
- *A freedom curve.* We measured how many random pre-filled cells a cube of each side tolerates before it can no
  longer be completed (half the trials succeed at about `4n²` cells for sides 7 to 9; side 10 had solver timeouts;
  `explorer/box-free/freedom/prefill.py`, log `prefill.txt`). The curve declines smoothly, with no visible cliff, so it
  cannot distinguish 16 from 17.

### 5.5 The top rung: excluding 20

The counting bound has only 1.3% slack at 20. A cap of 19 would follow from `S₃(20) ≤ 568`: every box-free
`20 × 20 × 3` stack has at most 84 cells constant across its three slices (the trivial bound is 88). A stack with
more than 84 constant cells would need either one slot equal to `PG(2,4)` minus a flag, or all six slots with exactly
95 ones (since `S₃ = 400 + 2N` is even, `N ≥ 85` leaves a total deficit of at most 6; audited). Nothing is published about
C4-free `20 × 20` matrices with 90 to 95 ones; Tan's SAT method [T] is the natural tool to list them. Off-the-shelf
solvers do not settle either case in an hour, nor the analogous question at side 12, where our best construction
reaches 51 of a trivial 63 (`explorer/box-free/upper/README.md`, PR 4155). The route may simply be false: at side 6
the best triple falls only 2 short of the trivial bound, and side 20 needs it to fall 4 short.

## 6. Conclusion

The largest box-free cube has side between 16 and 20. Our contribution is the lower bound of 16, an explanation of
why the construction behind it stops at 16, and a map of where a 17-cube could still hide.

- **16 exists** (BF-5, Lean-checked): double an affine-box-free 8-cube.
- **Doubling cannot go further** (BF-6, proved): no affine-box-free block is larger than 8.
- **Doubled 16-cubes are dead ends** (§4.2, computer-verified): none gains a slice on two axes, so no 17-cube
  contains one.
- **A 17-cube**, if it exists, contains only non-doubled 16-cubes and has almost no symmetry (§5.2).

Alm has conjectured that a box-free `2n`-cube forces an affine-box-free `n`-cube. This holds for every `2n ≤ 16`,
and by BF-6 it is equivalent to "no 18-cube exists", which would lower the ceiling from 20 to 17. A weaker
reading, that every box-free `2n`-cube arises by doubling, is false at 16: the non-doubled 16-cubes of §3.3 have no
pair of complementary slices on two of their axes.

Our working guess is that 16 is the answer, perhaps 17. The most useful next steps are (1) a proof of Alm's
conjecture, (2) a classification of near-extremal C4-free `20 × 20` matrices as a first step toward excluding 20,
and (3) settling the 33 unresolved symmetry types at side 17.

---

## Acknowledgements and division of labour

The research direction, the questions asked and the decisions about what to pursue were Christopher Gilson's. The
searches, proofs and write-up were produced with AI assistance (Claude, Anthropic), including an in-house audit
process in which a separate AI session re-derives each proof and re-runs each computation before it is recorded.
Ben Bailey (RocketSloth) ran helper search chunks for this project, also with AI assistance,
including chunks of the 17/18-cube symmetric searches and the `k = 9` doubling search. We thank Jeremy Alm for the
problem and for correspondence. The box-free 11-cube of [J] predates our work and is credited to its author.

## References

- [AM] J. Alm and J. Miller, box-free colourings of the cube, arXiv:2611.19635 (14 November 2026). *(Title and
  theorem numbers to be checked against the current arXiv version.)*
- [J] GitHub user Jac0xb, `alm-miller-box-free-colorings-lean` (28 November 2026): a box-free 11-cube with a Lean
  proof.
- [Z] Zarankiewicz numbers `z(n)`: standard tables (Guy; Afzaly–McKay). The extremal `20 × 20` configurations are
  classified in Damásdi, Héger and Szőnyi, "The Zarankiewicz problem, cages, and geometries".
- [B] G. Barba, "Intorno al teorema di Hadamard sui determinanti a valore massimo", Giornale di Matematiche di
  Battaglini 71 (1933), 70–86. *(To be checked against the original.)*
- [T] J. Tan, "An attack on Zarankiewicz's problem through SAT solving", arXiv:2203.02283.
