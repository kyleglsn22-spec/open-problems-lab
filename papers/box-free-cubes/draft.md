# A box-free 16-cube and the limits of doubling

**Draft.** Author: Christopher Gilson (with AI assistance, see Acknowledgements).
Status: no outside expert has reviewed this yet. Every computational claim points to a script and a log in this
repository (see the appendix). Statements marked *proved* have a written proof that passed our in-house audit.
Statements marked *computer-verified* rest on SAT-solver verdicts or Lean kernel checks, as stated. Statements marked
*conjecture* are not established. Work is ongoing and some numbers may change.

**Abstract.** Alm and Miller asked for the largest `n` such that the points of `[n]³` can be coloured with two colours
so that no box `{x₁,x₂} × {y₁,y₂} × {z₁,z₂}` is monochromatic, and proved `n ≤ 20`. We construct such a colouring
of `[16]³`; in their notation, `m(n) = 0` for every `n ≤ 16`. The construction doubles an `8 × 8 × 8` array that is
affine on no box, and we prove that no such array exists beyond side 8, so doubling cannot go further; the same
argument shows that no box-free cube larger than 16 is doubled even on two axes. We also show,
by an exhaustive computer check (SAT verdicts, no certificates yet), that a box-free 17-cube cannot contain a doubled 16-cube, and we record which
symmetries and search routes a 17-cube is now known to avoid.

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

The problem continues work on monochromatic boxes and rectangles in coloured grids by Fenner, Gasarch, Glover and
Purewal [FGGP] and Cooper, Fenner and Purewal [CFP]. Alm and Miller [AM] found box-free colourings for every
`n ≤ 10` and showed by a counting argument that every colouring of `[21]^3` has at least 21 monochromatic boxes
([AM], Cor. 7.7), so `N ≤ 20`. Their Problem 1 asks for `m(11)`, the
least number of monochromatic boxes in a colouring of `[11]^3`. Their local search reached colourings with 8 boxes,
and they conjectured `m(11) = 8`.

Within days, several people found box-free 11-cubes, so `m(11) = 0`. This answers Problem 1, refutes the
conjecture and gives `N ≥ 11`. The earliest we know of is Genkin's [G] (20 November 2026). The preprint gives a closed form via
cyclotomic classes in `𝔽₁₂₁`, invariant under a group of order 165. A box-free 12-cube appeared soon after on the
Trit3 site [Tr] (22 November 2026), invariant under the diagonal shift by 2 and the coordinate rotation, so
`N ≥ 12`. A further 11-cube, with a Lean proof, was posted on 28 November [J]. It is diagonally circulant:
`colour(x,y,z) = M[(x − z) mod 11][(y − z) mod 11]`. **None of these 11- or 12-cubes is ours.** We found our 11-
and 12-cubes (§2.1) independently, after [G], [Tr] and [J] were public. We did not know of [G] or [Tr] until
7 December 2026, so earlier versions of this draft wrongly called our 12-cube the first.

Write `m(n)` for the least number of monochromatic boxes in a 2-colouring of `[n]³`, as in [AM]. [AM] note (under their
Problem 2) that `m(12), m(13), …` are unknown. Our 16-cube shows **`m(n) = 0` for every `n ≤ 16`**, which settles the
values `m(12), …, m(16)`.

### 1.3 Why the ceiling is 20

The bound is from [AM]; their proof is elementary and counts rectangles inside one layer. Here is a second view of
the same bound, which counts pairs of layers and uses tabulated Zarankiewicz numbers [Z]; it shows where 20 comes
from. The parity step at the end is theirs.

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

### 2.1 Symmetric colourings: 11 and 12

A SAT solver cannot search `2^(n³)` colourings directly, so we imposed symmetry: we required the colouring to stay the
same under a group of moves on the grid, which reduces the number of unknowns to the number of orbits.

- **11-cube.** We found an 11-cube that is unchanged under `x ↦ x + 1` and `x ↦ u·x` (`u` a non-zero square
  mod 11), applied to all three coordinates at once, and under the rotation `(x,y,z) ↦ (y,z,x)`. It is described by
  9 bits. Like [J], it has the form `M[(x − z) mod 11][(y − z) mod 11]`.
- **12-cube.** This is *not* the first box-free 12-cube: [Tr] posted two on 22 November 2026, with the same
  symmetry. We found ours independently on 29 November. It is invariant under the diagonal shift `(x,y,z) ↦ (x+2, y+2, z+2)
  mod 12` and the rotation, which leaves 100 unknown bits; CaDiCaL solves it in about 35 s.

This family runs out quickly: every strongly symmetric design we tried at 12 and 13 (about 90 symmetry groups) is
unsatisfiable (solver verdicts without certificates).

### 2.2 A 14-cube, and how doubling was found

A search for a 14-cube with a weaker symmetry (a diagonal shift mod 14 that also swaps the colours, together with a
multiplier) found one.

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

### 2.4 The 16-cube

An `8 × 8 × 8` array affine on no box exists. SAT finds one in 0.1 s under a diagonal shift by 2, and there is
also a closed formula. Identify `[8]` with the field `F₈ = F₂[t]/(t³ + t + 1)` (the integer with binary digits
`b₂b₁b₀` is `b₂t² + b₁t + b₀`) and let `Tr(u) = u + u² + u⁴ ∈ {0,1}`. Then

  `f(x,y,z) = 0` if `x = y = z`;  `1` if `y = z ≠ x`;  `0` if `x = y ≠ z` or `x = z ≠ y`;
  `Tr((y − x)/(z − x))` if `x, y, z` are distinct

is affine on no box (checked over all boxes). Doubling it gives a **box-free 16-cube**, checked by brute force and
in Lean, and restricting gives a 15-cube. So **`16 ≤ N ≤ 20`**. The same rule in two dimensions doubles a `2 × 2` array
with an odd number of 1s (which is affine on no rectangle) into a `4 × 4` grid with no monochromatic rectangle, the
true maximum in the plane [FGGP]; no `3 × 3` array is affine on no rectangle, so in two dimensions doubling also stops
exactly at the answer.

*Later work.* Quintero [Q] (code and Zenodo preprint 17 December 2026; Hexagon v1 26 December 2026) independently gives a box-free
16-cube by a closed form of the same kind, `Tr((x + y)⁻¹(x + z)) + s_x + s_y + s_z` on `(F₈ × F₂)³`, an `F₈` trace
form doubled by parity bits, with a Lean proof. Our 16-cube (Lean-checked, 29 November 2026) predates it; [Q] does not
cite this work and appears to be independent.

The 16-cube is perfectly balanced: every line has exactly 8 red points, so its slot-matrix total is the minimum
`14,336` from §1.3. Its largest slot matrix has 64 ones against `z(16) = 67`, and the average slot uses 89% of
`z(16)`. The counting bound would require an average of 91.9% at 17, 94.1% at 18, 97.2% at 19 and 98.7% at 20.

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
16-cube (0 monochromatic boxes by brute force). Its 14 × 14 × 14 core is a doubled 7-cube. **But it is not a new kind of 16-cube:** on every axis the
two single slices turn out to be complementary to each other, so each axis splits into 8 complementary pairs, and
after renumbering the cube is a doubled 8-block (the 8-block has no affine box). The solver re-found the doubled type
of §2.4 by itself (whether `p = 7, s = 2` always forces this is open). The genuinely
non-doubled 16-cubes we know come from growing cores (§3.3).

### 3.3 Growing doubled cores freely

We also asked whether a doubled cube can be the *core* of a larger colouring with entirely free new slices
(sampled SAT verdicts; sample sizes as stated):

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

### 4.1 No affine-box-free block larger than 8 (proved)

**Theorem.** There is no `f : [k]^3 → {0,1}` that is affine on no box when `k ≥ 9`. So the doubling lemma gives
box-free cubes of side at most 16.

Since an affine-box-free block of side `k ≥ 9` restricts to one of side 9, it suffices to rule out `k = 9`; the
counting step below already rules out every `k ≥ 10` directly, and the determinant step handles `k = 9`.

*Counting.* Fix a rectangle `R = {y₁,y₂} × {z₁,z₂}` and look at the 4-bit pattern `f(x,·,·)|_R` on each
layer `x`. If two layers have patterns that differ by a constant and the first has even weight, `f` is affine on that
box. So for each `R`, at most 4 layers have even weight on `R`, and at least `k − 4` are odd. Within a single layer,
the number of odd rectangles is at most `C(k,2) · ⌊k²/4⌋`: for two rows differing in `w` places, only `w(k − w)`
column pairs give odd weight. Counting (layer, odd rectangle) pairs in two ways gives `⌊k²/4⌋ ≥ (k − 4)(k − 1)/2`,
which fails for every `k ≥ 10`.

*Determinant (`k = 9`).* At `k = 9` the inequality is tight, which forces every two rows of every layer to differ in
exactly 4 or 5 places. In the `±1` version `M` of a layer, two rows then have inner product `9 − 2d = ±1`; call it
`e_{yy'}`. Hamming distances satisfy `d(y,y'') ≡ d(y,y') + d(y',y'') (mod 2)`, so `e_{yy'}e_{y'y''}e_{yy''} = 1` for
any three rows, and therefore `e_{yy'} = s_y s_{y'}` with `s_y = e_{0y}`. Multiplying row `y` by `s_y` gives `M'` with
`M'M'ᵀ = 8I + J`, whose determinant squared would be `2²⁴ · 17`. That is not a perfect square, but `det M'` is an
integer. (This is the equality case of Barba's bound [B].) ∎

### 4.2 Doubled 16-cubes cannot grow (computer-verified)

§4.1 rules out bigger doubled cubes. A 17-cube could still contain a doubled 16-cube plus one extra slice per axis.
This section rules that out.

**Reduction.** Suppose a doubled 16-cube gains one new x-value and one new y-value. Let `K(z)` be the colour of the
corner cell (new x, new y, z). Boxes through the corner on two levels with `K(z₁) ≠ K(z₂)` are never monochromatic,
so all the pressure comes from levels where `K` has one colour. Choose one level from each of any 7 of the 8 residue
classes of `z`. Two colours on 7 corner cells put 4 of them in one colour. On those 4 levels the cube has the form
`g(x mod 8, y mod 8, z) + [x ≥ 8] + [y ≥ 8]` with `g` affine on no box, since adding a function of `z` alone keeps a
block affine-box-free.

**Proposition 4.2 (computer-verified).** For every `g : [8] × [8] × [4] → {0,1}` that is affine on no box, the `16 × 16 × 4` colouring
above has no extension by a new x-value and a new y-value with constant corner `K`.

*Verification.* The check is split into 512 pieces with sound symmetry breaking (per-residue slice swaps, then
double-lex order). **All 512 pieces are unsatisfiable** (CaDiCaL 1.5.3; about 31 CPU-hours in total, counting one run per piece (33 including
35 repeat runs), the hardest piece 2.8 hours). These are solver verdicts without proof certificates; a re-check with certificates (DRAT) or a
second solver would make the result airtight.

With the reduction: **no doubled 16-cube can gain a slice on two axes, so no 17-cube contains a doubled 16-cube.**

### 4.3 Doubling on two axes (proved)

The proof of §4.1 also handles colourings doubled on only two axes. Call a colouring of `[2k] × [2k] × [m]`
**doubled on x and y** if shifting by `k` along x flips every colour, and likewise along y, with no condition on z;
equivalently `c(x,y,z) = g(x mod k, y mod k, z) + [x ≥ k] + [y ≥ k]` for a block `g : [k] × [k] × [m] → {0,1}`.

**Lemma.** Such a `c` is box-free if and only if no `2 × 2` window `W` of `[k]²` shows the same even-weight pattern
on two different levels of `g`. (The patterns `γ + a_i + b_j` that make a doubled box monochromatic are exactly the
8 even ones on a `2 × 2` window.)

**Theorem 4.3.** If such a colouring is box-free, then `C(k,2)·(m − 8) ≤ m·⌊k²/4⌋`. Moreover, for `k = 9` this forces
`m ≤ 17`.

*Proof.* Each window is even on at most 8 levels, so there are at least `(m − 8)·C(k,2)²` pairs (level, window) with
the level odd on the window, while one level is odd on at most `C(k,2)·⌊k²/4⌋` windows (as in §4.1). At `k = 9` the
inequality reads `16m ≤ 288`; equality at `m = 18` forces every two rows of every level to differ in 4 or 5 places,
and the determinant argument of §4.1 applies to a single level. ∎

**Corollary.** No box-free cube of side `n ≥ 18` is doubled on two axes; since a doubled side is even, a box-free
cube doubled on two axes has side at most 16. (§4.1 is the three-axis case.) Doubling on a single axis gives exactly
the layer bound of [AM] (their Lemma 4.1), so it adds nothing below 20. Theorem 4.3 does not exclude a box-free
`18 × 18 × 17` brick doubled on two axes, which would contain a 17-cube; we have not searched for one.

---

## 5. What a 17-cube would need, and the searches that found none

Nothing in this section is a proof that no 17-cube exists. It records what we know about where a 17-cube could
hide, and the searches and routes that came up empty, so that the next attempt does not repeat them.

### 5.1 It cannot contain a doubled 16-cube

By §4.2 (computer-verified), no 17-cube contains a doubled 16-cube. So every 16-cube inside a 17-cube is one of the
genuinely non-doubled kind (§3.3).

### 5.2 It has almost no room for symmetry (computer-verified, with a time cap)

A symmetry of a colouring is a permutation of each axis, possibly combined with swapping axes and with swapping the
two colours, that maps the colouring to itself. Any non-trivial symmetry has a power of prime order, so it suffices
to rule out symmetries of prime order. We listed every conjugacy type of prime-order symmetry for side 17, added
"this map is a symmetry" to the box-free constraints, and asked a SAT solver. Of the 440 types, 174 are *inconsistent* (a colour-swapping symmetry would have to fix a cell)
and 233 were *unsatisfiable* within a 300-second cap. **The other 33 types are unresolved**, including the 17-cycle
acting diagonally (the "rolling table" below), so "every 17-cube is asymmetric" remains a goal, not a theorem. Independently, [G] (§7) reports SAT verdicts that
no box-free 17-cube is invariant under several diagonal groups ⟨T, C, M_u⟩.
At side 18 the sweep ruled out 291 of the 375 types it ran and stopped where every remaining type leaves at least
2,916 unknown cells.

### 5.3 The rolling table

The 11-cube of [J] has the form `c(x,y,z) = M[(x − z) mod 11][(y − z) mod 11]` for an `11 × 11` table `M`. This
ansatz is satisfiable instantly for every side from 3 to 11; at 12 there was no answer within 5 minutes, and at 13
and 15 none within 2 hours (twice each). Sides 14 and 16 were not tried. At 17 we split the search by fixing the first row of `M` to one representative of each orbit under the
affine maps `b ↦ ub + s` of `Z/17` and colour swap (261 orbits, checked independently by Burnside counting) and ran
each piece for one hour. When the search was stopped, 248 of the 261 pieces had reported, and every one had reached
the cap without an answer. **No rolling-table 17-cube was
found, and none was ruled out.**

### 5.4 Routes that cannot work as stated

- *Small stacks of slices.* The counting bound of §1.3 can be strengthened by asking how well three slices can do
  at once. At side 18 a box-free `18 × 18 × 3` stack has 72 constant cells, more than the 66 such an argument would
  need to exclude (a witness is stored with an independent checker). At side 17 the counting
  bound has more slack still: a 17-cube needs average slot size 68, which is 92% of `z(17) = 74`, while our 16-cubes
  already average about 89% of `z(16) = 67` (largest slot 96%). So small stacks are unlikely to exclude 17.
- *Growing a 17 × 17 × m box from a 16-cube.* Keeping a `16 × 16 × m` piece of one of our three 16-cubes and adding
  one new row and one new column succeeds for `m = 7` on 8 of the 9 (cube, axis) choices (`m = 6` on the last), and
  failed for `m = 8` in each of 30 random choices of the 8 levels on all 8 (cube, axis) choices that reached `m = 7`
  (`m = 8` was not tried on the ninth). A plain solver with no seed finds nothing even for `m = 7` within 15 minutes, so
  the longest `17 × 17 × m` box we know has `m = 7`.
- *A freedom curve.* We measured how many random pre-filled cells a cube of each side tolerates before it can no
  longer be completed (half the trials succeed at about `4n²` cells for sides 7 to 9; side 10 had solver timeouts). The curve declines smoothly, with no visible cliff, so it
  cannot distinguish 16 from 17.

### 5.5 The top rung: excluding 20

The counting bound has only 1.3% slack at 20. A cap of 19 would follow from `S₃(20) ≤ 568`: every box-free
`20 × 20 × 3` stack has at most 84 cells constant across its three slices (the trivial bound is 88). A stack with
more than 84 constant cells would need either one slot equal to `PG(2,4)` minus a flag, or all six slots with exactly
95 ones (since `S₃ = 400 + 2N` is even, `N ≥ 85` leaves a total deficit of at most 6; audited). Nothing is published about
C4-free `20 × 20` matrices with 90 to 95 ones; Tan's SAT method [T] is the natural tool to list them. Off-the-shelf
solvers do not settle either case in an hour, nor the analogous question at side 12, where our best construction
reaches 51 of a trivial 63. The route may simply be false: at side 6
the best triple falls only 2 short of the trivial bound, and side 20 needs it to fall 4 short.

## 6. Conclusion

The largest box-free cube has side between 16 and 20. Our contribution is the lower bound of 16, an explanation of
why the construction behind it stops at 16, and a map of where a 17-cube could still hide.

- **16 exists** (Lean-checked): double an affine-box-free 8-cube. So `m(n) = 0` for all `n ≤ 16`.
- **Doubling cannot go further** (proved): no affine-box-free block is larger than 8, and no box-free cube larger
  than 16 is doubled even on two of its axes (§4.3).
- **Doubled 16-cubes are dead ends** (§4.2, computer-verified): none gains a slice on two axes, so no 17-cube
  contains one.
- **A 17-cube**, if it exists, contains only non-doubled 16-cubes and has almost no symmetry (§5.2).

Our working guess is that 16 is the answer, perhaps 17. The most useful next steps are (1) ruling out an 18-cube, which would lower
the ceiling from 20 to 17, (2) a classification of near-extremal C4-free `20 × 20` matrices as a first step toward excluding 20,
and (3) settling the 33 unresolved symmetry types at side 17.

**Later work by others.** After this draft was written, Quintero [Q] posted, besides an independent 16-cube (§2.4),
several new results with Lean proofs: every colouring of `[21]³` has at least 1,050 monochromatic boxes (against 21
in [AM]), via a parity-sharpened lower bound on `ρ(4m+1, 4m+1)`; `m(n)/C(n,2)³ → 1/128`; a box-free
`16 × 16 × 18` brick; a colouring of `[17]³` with 220 monochromatic boxes; and exact values of `ρ(q, q)` for two
infinite prime-power families. None of these excludes a 17- or 18-cube, and none bears on the results of §4–5. We
have not audited [Q].

---

## Appendix: reproducibility

All files are in the public repository `kyleglsn22-spec/open-problems-lab`.

| Result | Files |
| --- | --- |
| 11-cube (§2.1) | `explorer/box-free/ansatz.py selftest` |
| 12-, 14-, 16-cubes (§2) | `explorer/box-free/cube12.txt`, `certs/cube14_chunk8.json`, `cube16.txt`; Lean `Lab/BoxFree/Cube12.lean`, `Cube14.lean`, `Cube16.lean` |
| 8-block formula (§2.4) | `explorer/box-free/doubling/trace.py 3`, `f8.json` |
| Slot percentages (§2.4) | `explorer/box-free/extend/balance.py` |
| Pairs and singles, growing cores (§3) | `explorer/box-free/extend/` (`pairs_singles.py`, `README.md`) |
| §4.1 full proof | `explorer/box-free/doubling/counting.md` |
| §4.3 full proof | `explorer/box-free/doubling/two-axis.md` |
| §4.2 reduction and check | `explorer/box-free/extend/c4chunk.py`, logs `explorer/box-free/logs/c4-chunk-*.jsonl` |
| Symmetry sweep (§5.2) | `explorer/box-free/symsweep/` |
| Rolling table (§5.3) | `explorer/box-free/rolltable/`, logs `explorer/box-free/logs/rt17-*.jsonl` |
| Stack, ladder, freedom curve (§5.4) | `explorer/box-free/upper/stack18/`, `explorer/box-free/ladder/`, `explorer/box-free/freedom/` |
| Excluding 20 (§5.5) | `explorer/box-free/upper/README.md` |

Internal labels used in the repository: BF-1 (11-cube), BF-3 (12-cube), BF-4 (14-cube), BF-5 (16-cube), BF-6 (§4.1),
BF-7 (§4.2).

## Acknowledgements and division of labour

The research direction, the questions asked and the decisions about what to pursue were Christopher Gilson's. The
searches, proofs and write-up were produced with AI assistance (Claude, Anthropic), including an in-house audit
process in which a separate AI session re-derives each proof and re-runs each computation before it is recorded.
Ben Bailey (RocketSloth) ran helper search chunks for this project, also with AI assistance,
including chunks of the 17/18-cube symmetric searches and the `k = 9` doubling search. We thank Jeremy Alm for the
problem and for correspondence. The box-free 11-cubes of [G] and [J] and the 12-cubes of [Tr] predate our work and are credited to their authors.

## References

- [AM] J. F. Alm and A. Miller, "Constructive and computational methods for extremal and near-extremal box
  colorings", arXiv:2611.19635 (14 November 2026).
- [CFP] J. Cooper, S. Fenner and S. Purewal, "Monochromatic boxes in colored grids", SIAM J. Discrete Math. 25(3)
  (2011), 1054–1068.
- [FGGP] S. Fenner, W. Gasarch, C. Glover and S. Purewal, "Rectangle free coloring of grids", arXiv:1005.3750
  (2010).
- [G] V. Genkin, "Box-free colorings of three-dimensional grids: an 11-cube, a Fano construction and new values of
  N(a,b)", preprint, Zenodo, doi:10.5281/zenodo.24397815 (v1, 20 November 2026); v2 doi:10.5281/zenodo.24457907
  (23 November 2026).
- [Tr] Trit3, "Box-free 2-colourings of the 12 × 12 × 12 and 5 × 7 × 51 grids", trit3.com/research (22 November
  2026).
- [J] GitHub user Jac0xb, `alm-miller-box-free-colorings-lean` (28 November 2026): a box-free 11-cube with a Lean
  proof.
- [Z] Zarankiewicz numbers: `z(16), …, z(20) = 67, 74, 81, 88, 96` as recomputed in [T] (R. K. Guy's earlier table
  had errors elsewhere, corrected by McKay and Kay); `z(20) = 96` and the uniqueness of its extremal configuration are
  in G. Damásdi, T. Héger and T. Szőnyi, "The Zarankiewicz problem, cages, and geometries", Annales Univ. Sci.
  Budapest. 56 (2013), Cor. 3.19; `z(21) = 105` is Reiman's bound, attained by `PG(2,4)`. *(Table values to be
  re-checked against [T] before submission.)*
- [B] G. Barba, "Intorno al teorema di Hadamard sui determinanti a valore massimo", Giornale di Matematiche di
  Battaglini 71 (1933), 70–86. *(To be checked against the original.)*
- [Q] B. Quintero, "Algebraic, extremal, and asymptotic results on box-free 2-colorings of grids", Hexagon 2612.08334
  (v1, 26 December 2026), doi:10.5281/zenodo.25372812 (Zenodo, 17 December 2026); code github.com/king-tero/box-free-grid-colorings (from
  17 December 2026).
- [T] J. Tan, "An attack on Zarankiewicz's problem through SAT solving", arXiv:2203.02283.
