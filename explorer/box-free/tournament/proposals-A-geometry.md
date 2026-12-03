# Proposals, seat A (finite geometry / structure lens)

Folder: `tour2/a/`

Notation used throughout. A 20 × 20 × 3 stack is three 0/1 matrices `A_0, A_1, A_2`. A cell is *constant* if the
three slices agree on it; `N` = number of constant cells, `S₃ = 400 + 2N`. `T` / `T'` = cells constant 1 / constant 0
(`|T| = N₁`, `|T'| = N₀`). The colour-1 slots are `T ∪ P_a` (a = 1, 2, 3) with disjoint "petals" `P_a`, the
colour-0 slots are `T' ∪ Q_a`. For a row `r`: `t₁, t₀` = number of its cells in `T, T'`; `c_r = t₁ + t₀`;
`u` = number of its majority-1 cells. A row is *full* in a slot if it has degree 5 there.

Two hand facts used below (each a three-line count):

- **Row accounting.** The six slot degrees of a row sum to `20 + 2c_r` (a non-constant cell lies in exactly one
  slot, a constant one in three). If all six degrees are ≤ 5: `c_r ≤ 5`, and always `5 + 2t₀ ≤ u ≤ 15 − 2t₁`.
  A row full in all six slots has `t₁ + t₀ = 5`, petal sizes `5 − t₁` (colour 1) and `t₁` (colour 0), and
  exactly 10 ones in each slice (the three slice rows are pairwise orthogonal as ±1 vectors).
- **(F, ε) normal form.** The 8 cell patterns are in bijection with `GF(4) × GF(2)`: write the three slices as
  `A_i = λ_i(F) + ε` where `λ_1, λ_2, λ_3` are the three nonzero GF(2)-linear maps `GF(4) → GF(2)`,
  `F : grid → GF(4)`, `ε : grid → GF(2)`. Constant cells = `F⁻¹(0)`. The six slots are exactly the six sets
  `{F = a·ε}` and `{F = a·(1+ε)}`, `a ∈ GF(4)*`. So a stack is "six incidence structures cut out of one
  GF(4)-valued matrix"; box-free means all six are C4-free.

---

## Proposal 1

**Title.** The affine-shift family: an explicit stack with `N = 80`, and the "common affine block" question it isolates

**Wall.** 3 (it tests whether the target `S₃(20) ≤ 568` of walls 1 and 2 is true at all), with a hand lemma that
removes one sub-case of walls 1 and 2.

**Statement.**
(a) *Construction (verified by brute force).* Rows = 16 affine points `(x, y)` of `AG(2,4)` plus 4 extra rows;
columns = the 20 affine lines, in 5 parallel classes of 4 (`(m, c)`: `y = mx + c`; and `x = c`). On affine rows put
`F(p, L) = y + mx + c` (resp. `x + c`) and `ε = ε(class of L)`, any choice of the 5 class bits. Equivalently, in
each class the three slices are the indicator functions of three 2-subsets of GF(4) forming a "star"
`{ab, ac, ad}` (ε = 1) or a "triangle" `{ab, ac, bc}` (ε = 0), applied to the label of the line of that class
through the point. On the 4 extra rows, every class of 4 columns gets one non-constant pattern, arranged so that no
pattern repeats in a row or in a class (a 4 × 5 partial Latin array on 6 symbols). Result: box-free, slot sizes
(92, 96, 92, 96, 92, 92), `S₃ = 560`, **`N = 80`**. All six slots contain the same `AG(2,4)` on the 16 affine rows,
with lines relabelled inside parallel classes.
(b) *Lemma (hand proof).* If 16 rows are full in all six slots and the six affine planes they form (BF-9 Lemma 1)
have the same parallel classes as partitions of the columns, then the other four rows contain no constant cell, so
`N ≤ 80`. Proof: an outside row lies, in each slot, inside one class (BF-9 Lemma 3), at most 4 cells. A cell `111`
at column `c₀` forces all three colour-1 slots into the class of `c₀`, so `u ≤ 4`; the other ≥ 16 cells are
majority-0 and must be covered by three colour-0 slots of degree ≤ 4: 16 > 12. Same for `000`.
(c) *Conjecture A.* The hypothesis on parallel classes can be dropped: if 16 rows are full in all six slots, then
`N ≤ 80`. Equivalently: six affine planes of order 4 on a common 16-point set, lines indexed by the same 20
columns, in double-sunflower position (three share exactly `T`, three share exactly `T'`, every flag of the
complete bipartite graph in exactly one petal or core), cannot leave room for a constant cell in a 17th row.
(d) *Question B (the real one).* Is `N ≥ 85` reachable from this family by breaking the common block (see cheapest
test)? Either answer is decisive for the triple route.

**What it would close.** (b) already closes the sub-case "one common affine block with common parallelism" of both
Case I and Case II. (c) would close every stack with 16 commonly full rows. What remains: stacks whose 30
(Case II) or 24..30 (Case I) units of row deficiency are spread so that no 16 rows are full everywhere. If (d)
comes out SAT, walls 1 and 2 are false as stated (`S₃(20) ≥ 570`), the triple route is dead, and effort should go
to "cannot extend to a cube" or to other routes.

**Why it might be true / work.** The count `t₁ + t₀ = 5 = q + 1` for a full row holds only at q = 4 (in general a
full row has `(q+1)(6−q)/2` constant cells), and the 2-subsets of GF(4) are exactly the cosets of its three
order-2 subgroups: that is why three slices fit perfectly on an affine row, class by class, at q = 4 and nowhere
else. The family is therefore the natural extremal candidate, and its only loss is on the four non-affine rows,
where the plane structure forces `c = 0`. Getting past 80 needs slots whose affine blocks or parallelisms differ,
which is a small, well-posed design question rather than a blind SAT instance.

**Cheapest test.** For (c)/(d), with a SAT solver (none on this machine): (i) pin the 16 affine rows of slot
`E_01` to `AG(2,4)`, require all six slots to be full on those 16 rows (degree-5 cardinalities), leave everything
else free, ask for one constant cell in rows 17–20: this is Conjecture A, about 1200 variables but with 16 rows
almost determined by the plane; (ii) impose invariance of each slice under a translation subgroup of order 4 or 2
(the construction is invariant under all 16 translations; orbits drop the instance to about 110–210 orbit
variables per slice) and ask `N ≥ 81`, then `N ≥ 85`. Each should take minutes if the structure is as rigid as it
looks. Calibration at q = 3 is **not** meaningful here (see Proposal 4).

**Prior-art check.** The notes record `N ≈ 48` (annealing) and 54 (annealing with one slot pinned) at k = 20, and
the "sunflower" construction `G, sG, s²G` at k = 12 (N = 51 of 63). The affine-shift family is different: all six
slots are simultaneous relabellings of one affine plane, and it reaches 80 of the trivial 88 with no search. The
(F, ε) normal form is not in the notes. The lemma is a direct corollary of BF-9 Lemmas 1 and 3.

**Evidence gathered.** `affine80.py` builds the stack for all 32 choices of class bits and brute-force checks it:
0 monochromatic boxes, slots (92, 96, 92, 96, 92, 92), N = 80 every time; one instance saved as `stack80.txt`
(three 20-line blocks). Simulated annealing started from `stack80.txt` (`sa.c`, 4 runs × 170 s, all cells free;
`sa2.c`, 4 runs × 100 s with only 5, 6 or 8 rows free, the rest pinned) never found a box-free state with
N ≥ 81. That is weak evidence for a local maximum only: annealing is known to be poor on this landscape.

**Risk.** (a), (b): done. Conjecture A: 60 % that it survives test (i); what kills it is a sunflower of affine
planes with different parallelisms (I showed such sunflowers exist for the colour-1 side alone, e.g. a 3-cycle on
three concurrent lines). Question B: I put about 35 % on "N ≥ 85 exists". The numerology (80 from pure algebra,
88 the ceiling, parity the only known obstruction at 21) makes existence a live possibility, which is exactly why
this test should come before more work on proving walls 1 and 2.

---

## Proposal 2

**Title.** Case II under an order-5 symmetry is exactly "six anti-flag pieces": a small decisive existence scan

**Wall.** 1

**Statement.** Let `g` be a permutation of the grid acting on rows and on columns as four 5-cycles each, and
suppose each slice is `g`-invariant. Then (hand facts): (i) every slot size and `N` are multiples of 5, so within
`S₃ ≥ 570` the only possibility is `N = 85` with all six slots equal to 95, i.e. exactly Case II; (ii) each slot is
then a 95-piece with an automorphism of order 5, and a collineation of order 5 of `PG(2,4)` fixes exactly one
point and one line, not incident, so all six slots are anti-flag pieces whose missing point and line are the
fixed ones; rows and columns split as 15 + 5 for every slot in the same way. (iii) Under the full Singer group
`Z_15` of the anti-flag stabiliser no such stack exists (killed by hand, see below). Proposed claim to decide:
**no `Z_5`-invariant Case II stack exists.** The instance has 80 cell orbits per slice (240 variables).

**What it would close.** If UNSAT: Case II stacks have no order-5 symmetry; a negative result on the most natural
symmetric sub-family, and a tested encoding (the (F, ε) form plus the row facts) to reuse for the asymmetric case.
If SAT: Case II exists, wall 1 changes from "show no stack" to "show it does not extend", and the witness shows
how six plane pieces actually sit together. Remaining either way: asymmetric Case II.

**Why it might be true / work.** Plain SAT failed because nothing in the instance tells the solver that slots are
planes. Here the symmetry forces the piece type (anti-flag), the common 15 + 5 split and the block structure
(15 × 15 block: orbits of size 5 under `Z_5`, circulant under `Z_15`), and cuts the variables by 5. The `Z_15`
case dies to a one-line parity count, which suggests the `Z_5` case is small enough to finish and is not
trivially dead (the parity count does not apply: 15-orbits split into three 5-orbits).

**Cheapest test.** `case2.py`-style encoding with slice variables indexed by `g`-orbits, all six slots = 95,
row/column degrees ≤ 5, each slice row sum 10 on rows that are full; `g` = an order-5 element of the anti-flag
stabiliser from `pg.py` (any semiregular `g` of this cycle type is conjugate to it inside the grid's row/column
symmetric groups, so one `g` suffices). Minutes on one core, I expect. No q = 3 calibration (not faithful).

**Prior-art check.** `case2.py` pins one slot and uses no symmetry; `gsat.py`/`ansatz.py` use symmetry for
constructing cubes, not for the triple problem. This is a variant in method (symmetric SAT), new in the hand
reductions (i)–(iii).

**Evidence gathered.** Hand only: (i), (ii) as stated. (iii): under `Z_15` a slot is given by a difference set
`D ⊂ Z_15` in the 15 × 15 block and one residue mod 5 in each of the three other blocks; 95 ones and degrees ≤ 5
force `(|D|, e, f, g) = (4, 1, 1, 1)` in every slot; then the 15 × 15 blocks `S_i ⊂ Z_15` of the slices satisfy
`|S_i ∩ S_j| = 4` and `|S̄_i ∩ S̄_j| = 4`, so `|S_i| + |S_j| = 15` for all three pairs: sum 22.5. Not run: the
`Z_5` instance (no SAT solver here).

**Risk.** As a test it cannot fail to be informative. Chance the `Z_5` instance is UNSAT: 75 %. Chance it finishes
in an hour: 70 %.

---

## Proposal 3

**Title.** Two-axis rigidity: non-collinear pairs of z-slots are non-concurrent pairs of x-slots

**Wall.** 3 (uses all 20 slices and two axes at once)

**Statement.** In a box-free 20-cube, for a pair of layers `{x, x'}`, a pair of z-values `{i, j}` and a colour γ,
say the pairs are *joined* if some `y` has the face `{x, x'} × {y} × {i, j}` monochromatic γ (then `y` is unique).
(i) *Duality (trivial but unused so far).* Rows `x, x'` are joined in the z-slot `S^z(i, j, γ)` iff columns `i, j`
are joined in the x-slot `S^x(x, x', γ)`. So the unjoined relation `U_γ ⊂ pairs(X) × pairs(Z)` is at once the
family of "non-collinear row pairs" of all z-slots and of "non-concurrent column pairs" of all x-slots.
(ii) *Fibre shapes (computed).* For a 96-piece the unjoined row pairs form a `K₄` (the 4 deficient rows), and
likewise the columns; for the anti-flag 95-piece a `K₅` on both sides; for the three flag-minus-incidence types a
`K₄` plus a star (9 or 10 pairs). In general a slot with `96 − d` ones and degrees ≤ 5 has at most `6 + 4d`
unjoined pairs.
(iii) *Exact budgets.* For each axis, (line excess) + (slot deficit) = 480 exactly:
`L_z + D_z = 480` with `L_z = Σ_lines (r − 10)²`, `D_z = Σ_slots (96 − |S|)`; hence at least 140 of the 380 z-slots
are plane pieces (deficit ≤ 1), and the same for x-slots and y-slots. Layer form: in the layer `x`, with
`agree_x(i, j)` = number of `y` where slices `i, j` agree, `Σ_{i<j} (10 − agree_x(i, j)) = 100 − L_z(x)`, and
`10 − agree_x(i, j) ≡ w_i(x) + w_j(x) (mod 2)` where `w` are the weights of the two y-lines; and
`Σ_{i<j} (10 − agree_x(i,j))² = Σ_{y<y'} (10 − agree_x(y,y'))²` (Frobenius norm of `MMᵀ` and `MᵀM`).
(iv) *Conjecture C.* There is no "clique-fibred relation with budget": no pair of relations `U_0, U_1` on
`pairs([20]) × pairs([20])` whose fibres on both sides have the shapes in (ii) for at least 140 fibres per side
and at most `6 + 4d` pairs otherwise, with `Σ d ≤ 480` on each side, and compatible with (iii).

**What it would close.** Conjecture C would give cap 19 outright, with no classification of 90–94 pieces (only
the bound `6 + 4d` on their fibres is used). Short of that, the duality gives every x-slot information about 190
z-slots at once, which is the missing coupling in the triple reduction (three slices see no second axis: inside a
20 × 20 × 3 stack the x-slots are only 20 × 3 and impose nothing new, so walls 1 and 2 are closed systems; any
proof that uses "cannot extend" has to pass through something like (i)).

**Why it might be true / work.** In the idealised case where all fibres are `K₄`: for fixed `x` the graph
`A_x = {ij : x deficient in S^z(i,j,γ)}` has exactly 38 edges and is covered by the 19 cliques `Z_{xx'}`, every
edge in exactly 3 of them; components that do this (`K₅` with its five `K₄`s, a `K₄` taken three times) need 22
vertices to make 38 edges, more than 20, so other components (with repeated or overlapping cliques, or `K₅`/`K₆`
fibres from 95-slots) are forced. This is a rigid design-type condition of the kind that tends to have no or few
solutions; it is the 3D shadow of "the 4 missing points are collinear".

**Cheapest test.** (1) Measure on the lab's own data: for `cube16.txt` compute `U_γ` and check how far the fibres
are from cliques (expected: far, since 16 is not near-extremal; this only validates code). (2) The real test:
exhaustive or SAT search for the idealised structure at "all fibres `K₄`/`K₅`" on 20 points (variables: one
4- or 5-subset per pair on each side, with `{x,x'} ⊂ X_ij ⇔ {i,j} ⊂ Z_xx'`); if it has solutions, Conjecture C
needs the weights and parity of (iii) and is much harder. Under 1 CPU-hour with a solver and symmetry breaking.

**Prior-art check.** The notes use one axis only (slot matrices for z-pairs) and say "all three axes at once" is
open. The count through monochromatic `xz`-rectangles is the same inequality as the README's (I checked: it gives
a 5.8 % slack bound, weaker), so (iii) alone is **not** new; the new part is the duality (i) with the fibre
shapes (ii) as a structural, not counting, constraint.

**Evidence gathered.** `fibres.py`: unjoined graphs of the five piece types: flag-96 `K₄ / K₄`; anti-flag
`K₅ / K₅`; flag-minus-incidence types with (rows, columns) = (10, 10), (10, 9), (9, 10) pairs, degree sequences
`[4,4,3,3,3,1,1,1]` or `[7,3,3,3,1,1,1,1]` / `[3,3,3,3,3,1,1,1]`. Hand: the identities in (iii), the 38-edge count,
and the rank bound (a layer with balanced lines needs `Σ (10 − agree)² ≥ 53`, which the 100 available units
supply, so no contradiction from rank alone). Not run: test (2).

**Risk.** 30 % that the idealised structure has no solution (which would be a strong sign); 10 % that this leads to
cap 19 within weeks. What kills it: the idealised structure exists in abundance and slots of deficit ≥ 2 (up to
240 per axis) give too much freedom.

---

## Proposal 4

**Title.** Stop calibrating on q = 3; use the row facts and (F, ε) as the Case II/I encoding and calibrate on q = 4 sub-objects

**Wall.** 1 and 2 (method)

**Statement.** (i) *q = 3 is not a faithful analogue.* A row full in all six slots has `(q+1)(6−q)/2` constant
cells: 6 of 12 at q = 3 (with `t₁, t₀ ∈ {2,3,4}`), 5 of 20 at q = 4, 3 of 30 at q = 5, 0 at q = 6. Likewise the
counting bound is tight (399 vs 400) only for 2 colours at q = 4; the relation is `q ≈ (number of colours)²`. The
affine-shift family of Proposal 1 does not even exist at q = 3 (three subsets of GF(3) with all pairwise
intersections and co-intersections of size 1 would have sizes summing to 4.5). So "did not finish at q = 3" and
"N = 51 of 63 at k = 12" say little about k = 20.
(ii) *Encoding.* Replace the three slice bits per cell by the pattern in `GF(4) × GF(2)`, and add, for Case II:
`t₁ + t₀ = 5` and slice weight 10 on rows full in all slots; `5 + 2t₀ ≤ u ≤ 15 − 2t₁` for every row; every row
and column has even total deficiency; at least 5 rows and 5 columns are full in all six slots; the unjoined-pair
graphs of each slot are among the shapes of Proposal 3 (ii). (iii) *Calibration objects at q = 4:* the 16 × 20
and 15 × 20 sub-stacks (affine rows only) and Conjecture A, which are small and have the same arithmetic as the
full problem.

**What it would close.** Nothing by itself; it is the encoding under which Proposals 1 (c), (d) and 2 are meant
to be run, and it removes a misleading calibration. What remains: everything.

**Why it might be true / work.** The existing `case2.py` gives the solver degrees ≤ 5 and slice weights only;
the facts above are consequences the solver cannot find by unit propagation (they are counting identities), and
in Case II they fix the type of 5 or more whole rows.

**Cheapest test.** Run `case2.py` at q = 4 on the 16-row sub-problem with and without the added constraints and
compare conflicts to a fixed depth; 30 minutes.

**Prior-art check.** The parity fact is in `stability/README.md`; the rest are small extensions of it. Honest
label: a variant / toolkit, not a new idea; the q = 3 warning is the part I would not want lost.

**Evidence gathered.** Hand derivations only (each is a two-line count; the full-row fact was cross-checked on
`stack80.txt`, where the 16 affine rows have 5 constant cells and 10 ones per slice).

**Risk.** Low risk, low reward. 50 % that the added constraints change solver behaviour noticeably.

---

## Killed during this pass

- **Homology-twisted sunflower** (colour-1 slots `G, hG, h²G` with `h` an order-3 homology acting on line labels;
  core 45 in the full plane, which looked like a perfect fit for `N₁ + N₀ = 85`): dead by the row inequality.
  Wherever the removed point and line are placed, some row or column fixed by `h` (the centre, a point of the
  axis on the removed line, or the line joining the removed point to the centre) has 4 cells in `T` and no
  petal cell, leaving 16 majority-0 cells for three slots of degree ≤ 5 with `16 + 2t₀ ≤ 15`: impossible.
- **`Z_15`-invariant Case II** (Singer group of the anti-flag stabiliser): slice blocks would need
  `|S_i| + |S_j| = 15` for all three pairs; total 22.5.
- **Slice-cycling `Z_3` symmetry with a pure column (or pure row) action**: fixed columns would be all-constant,
  20 constant cells in a column against the bound 5.
- **Counting through monochromatic `xz`-rectangles of the y-layers**: valid but weaker (needs ≥ 68,000 of at most
  72,200; 5.8 % slack against the README's 1.3 %).
- **Rank / Hadamard obstruction per layer** (20 pairwise orthogonal balanced ±1 rows cannot exist): quantitative
  form needs `Σ (10 − agree)² ≥ 53` per layer, and the deficient rows of perfect slots already supply 100.
- **"16 commonly full rows ⇒ N ≤ 80" without the parallelism hypothesis**: my first proof was wrong (the six
  affine planes can have different parallel classes); demoted to Conjecture A.
- **q = 3 version of the affine-shift family**: does not exist in full (4.5 argument); the best partial version
  has at most one constant cell per class and row, about 36–40 of 63 by hand count (not run), below the lab's 51.
- **Annealing upward from the N = 80 stack**: 8 runs, no box-free state with N ≥ 81 (not a proof of anything).

Time spent (your estimate, minutes): 115

Files read: `tour2/BRIEF.md`;
in `/home/user/open-problems-lab/explorer/box-free/`: `README.md`, `upper/README.md`, `upper/sunflower.py`,
`stability/README.md`, `stability/pg.py`, `stability/case2.py` (directory listings of `upper/`, `stability/`,
`stability/logs/`, `upper/stack18/`); `/mnt/project-files/box-free/neighbour-scout-dec3.md`.
Files written (all in the folder above): `proposals.md`, `affine80.py`, `stack80.txt`, `fibres.py`, `sa.c`,
`sa2.c`, `sa_*.log`, `sa2_*.log`.
