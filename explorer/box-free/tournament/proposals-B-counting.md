# Proposals (lens: counting, weighting, LP) for "no box-free 20-cube"

Notation used throughout. `c` is a 2-colouring of `[20]^3`. For a direction `b ∈ {x,y,z}`:
`E_b = Σ over the 400 lines in direction b of (r − 10)²` (`r` = number of ones on the line) and
`D_b = Σ over the 380 slots of direction b of (96 − |S|)`. The basic count is the identity
`D_b + E_b = 480` (so `E_b = 100 + #96-slots − Σ_{slots ≤ 94}(96 − |S| − 1)`).
"H95" = every slot matrix, in all three directions, has ≥ 95 ones (so BF-9 applies to all 1140 slots).
For a slot `S`, `e_r = 5 − deg(r)` for a row or column `r`; `X(S) = Σ_rows e(e−1) + Σ_cols e(e−1)`.
By BF-9: a 96-slot has all `e ∈ {0,1}`; a 95-slot has all `e ∈ {0,1}` except that the type
"flag minus an incidence at a point of the removed line" has exactly one row with `e = 2`, and its transpose
has exactly one such column. Call that row/column the slot's **special**. Every slot has at most one special.

---

## Proposal 1

**Title.** Slice Gram identities across axes, and a certificate that no box-free 20-cube has all slots ≥ 95

**Wall.** 3 (other route; cube level, all three axes at once)

**Statement.**
Fix an x-slice `M` (20 × 20, rows `y`, columns `z`). For columns `i<j` and colour `γ` let
`e_γ(i,j) = 5 − #{y : M[y][i] = M[y][j] = γ}`; this is `e` of row `x` in the z-slot `(i,j,γ)`. Let
`ρ_i` = (column sum) − 10, `ρ'_y` = (row sum) − 10, `s = Σρ_i²`, `s' = Σρ'_y²`, `δ = Σρ_i`. Define the same
quantities `e'` for row pairs (these are `e` of row `x` in the y-slots). Then, for **every** 0/1 matrix:

- (I1) `Σ_{i<j} (e_1 + e_0) = 100 − s'`  (and `Σ_{y<y'} (e'_1 + e'_0) = 100 − s`);
- (I2) `e_1(i,j) − e_0(i,j) = −(ρ_i + ρ_j)`, hence `Σ_{i<j} (e_1 − e_0)² = 18 s + δ²`;
- (I3) `Σ_{i<j} (e_1 + e_0)² = Σ_{y<y'} (e'_1 + e'_0)²` (both are `(tr (MᵀM)² − 8000)/8` for the ±1 version);
- (I4, from I1–I3) `s' − s = (X_rows-side − X_cols-side)/8`, where `X` sums `e(e−1)` over the pairs of that side.

Summed over the 20 slices, (I2) is a cross-axis law: `18·E_y + Σ_x δ_x² = Σ_{z-pairs} Σ_x (e_1 − e_0)²`,
i.e. the imbalance of the lines in direction y is paid for by the row-degree mismatch between the two colour
slots of every pair of z-slices.

**Claim T95 (derived here, machine-checked bookkeeping, NOT audited).** There is no box-free 20-cube
satisfying H95. Sketch:
1. Under H95, `e ∈ {0,1,2}`, so `|ρ_i + ρ_j| ≤ 2` for all pairs on every slice side; with (I1) (`Σ|ρ_i+ρ_j| ≤ 100 − s'`)
   only 33 side types survive (nonzero entries: `p` ones and `m` minus-ones; or one `±2` with ≤ 3 entries of the
   opposite sign `∓1`; or `(2,−2)`).
2. A pair with `|ρ_i+ρ_j| = 2` forces `(e_1,e_0) = (2,0)`: the slot is special at this row. So a side with
   `n_2` such pairs consumes `n_2` specials of that slot family; (I3) forces extra specials when the two sides
   of a slice have different energy (`(8b+4c) − (8b'+4c') = (2s' + n_1) − (2s + n_1')`, `b` = pairs of type (2,2),
   `c` = pairs of type (2,1)). 68 slice types `(side, side')` survive.
3. Every slice type with even weight has `specials ≥ 8·(s+s') − 60`; odd weight: `≥ 8·(s+s') − 74`.
4. Supply: direction-b slots give at most `#95-slots = 480 − E_b` specials. Sum over 60 slices:
   `16·ΣE − 3600 − 14K ≤ Σ specials ≤ 1440 − ΣE`, `K` = number of slices of odd weight. So `ΣE ≤ 296.5 + 0.83K`.
5. H95 gives `E_b ≥ 100`, and slice weights satisfy `|δ_i + δ_j| ≤ 1` for all pairs, so each direction has at
   most one slice with `δ = +1` and one with `δ = −1`, the rest `δ = 0`; each odd slice forces ≥ 18 slots of
   size 96 in its direction, so `ΣE ≥ 300 + 18K`. Contradiction for every `K`.

**What it would close.** Not a wall by itself. It kills the cube-level version of Case II ("every slot is a
BF-9 piece"), so any box-free 20-cube must contain slots with ≤ 94 ones: the cube cannot be assembled from
classified pieces only. What remains: cubes with slots ≤ 94, in particular the balanced regime (all `E_b` small,
≥ 100 slots per direction at ≤ 94), which passes every degree-level count I tried (see Killed). The identities
are also new exact linear side-constraints for any structured search (they are invisible to the 3-slice SAT).

**Why it might be true / work.** The plain count uses only the first moment of each slice's Gram matrix. (I2)
and (I3) are the second moment, and they tie the three directions together: unbalanced lines are needed to keep
`D_b ≤ 380`, but an unbalanced line can only be absorbed by slots with a degree-3 row, and BF-9 says each
95-piece has at most one. The margin is thin (296.5 vs 300), which is the main risk.

**Cheapest test.** (a) Independent re-derivation of the 33/68 type tables and of step 3 (a 100-line script;
mine is `slicetypes.py`). (b) Audit of step 5's count of forced 96-slots and of "at most one special per
95-piece" against `stability/pg.py`. (c) Build an explicit 20 × 20 matrix of slice type `(2,2)-(2,2)` or
`(2,−1,−1)-(2,−1,−1)` with all codegrees in {3,4,5} and check the predicted counts on it.

**Prior-art check.** The notes have the pair/line count (`D + E = 480` in my notation), the parity fact for
rows of a 3-stack, and "per-row bookkeeping forces constant cells to spread evenly". Nothing in the notes uses
two axes at once or the Gram second moment. Alm–Miller's 21 proof is the degenerate case (all `e = 0`).
T95 is a cube-level statement and does not touch the lab's triple reduction.

**Evidence gathered.** `ident.py`: (I1)–(I4) hold exactly on 120 random matrices (n = 12, 16, 20; (I4) with
factor (n−4)/2) and on all slices of `cube16.txt`. `slicetypes.py`: enumerates side and slice types and
verifies step 3 (minimum of `specials − 8·energy + 60` is 0 over even types, −14 over odd types) and step 4/5
(`8.5·(600+36K) − (5040+14K) = 60, 352, …> 0` for K = 0..6). Hand check of two rows of the table:
`(3,3)-(2,2)` is impossible by (I3) (108 ≠ 124); `(2,2)-(2,2)` needs 2 specials per side.

**Risk.** 70% that T95 survives an audit. Killers: an overlooked 95-piece feature that supplies a second
special; an arithmetic slip in the type table (margin is 1 special per slice); a mistake in step 5. Even if
T95 is right, it is a partial result: it does not exclude cubes containing 94-slots.

---

## Proposal 2

**Title.** BF-9 two below the maximum: C4-free 20 × 20 matrices with 94 ones, by the same convexity counts plus one tiny enumeration

**Wall.** 2 (and it is the input Proposal 1 needs to go beyond H95)

**Statement.** Conjecture: every C4-free 20 × 20 0/1 matrix with 94 ones embeds in PG(2,4) (plane minus a flag
minus two incidences, or minus an anti-flag minus one). Reduction already in hand: (i) Lemma 2 of BF-9 holds
verbatim at 94 (d = 6: 93 > 91; d = 7: 90 > 78; …), so all degrees ≤ 5; (ii) so ≥ 14 columns and ≥ 14 rows are
full; (iii) if ≥ 16 columns (or rows) are full, Lemma 3 embeds it (the four remaining lines carry ≥ 14 ones and two
in one parallel class carry ≤ 5 + 4 + 4 = 13); (iv) 15 full columns: the Lemma 5 count is again tight
(`Σk = 75`, `ΣC(k,2) = 105`), so the same argument embeds it; (v) open case: exactly 14 full columns and exactly
14 full rows, six columns and six rows of degree 4. There `Σk_r = 70`, `ΣC(k_r,2) ≤ 91`, and the only row
profiles are `4^10 3^10` (one pair of full columns shares no row), `4^11 3^8 2^1`, and `5^1 4^8 3^11` (both with
every pair sharing a row). This is a near-linear space on 14 points with 20 lines: a finite enumeration that
finishes in seconds.

**What it would close.** The sub-case of Case I in which no slot drops below 94 (deficit profiles using only
0, 1, 2), and it turns the slice LP of Proposal 1 into a statement about cubes with slots ≥ 94 (it would bound
the number of 94-slots and `E_b` from both sides). Still open after it: slots with 90–93 ones.

**Why it might be true / work.** Every count in BF-9 has slack ≤ 1 at 94 instead of 0, so the equality analysis
turns into "equality or one defect", which is still rigid.

**Cheapest test.** Enumerate case (v) directly (14 points, 20 lines, profiles above, then add the six short
columns); or run the lab's `z95.py`-style SAT query "94 ones, 14 full rows, 14 full columns, not a sub-plane".
Calibration warning: at q = 3 the analogue (43 ones) already loses Lemma 2 (`lemma2_ext.py`: fails at d = 5),
so q = 3 is NOT a faithful calibration for Z − 2; q = 5 keeps Lemma 2 down to Z − 3.

**Prior-art check.** Direct variant of BF-9 (same lemmas, one step lower). The notes say 90–94 is unclassified
and suggest a Tan-style classification; they do not record that Lemma 2 survives at 94 and dies at 93.

**Evidence gathered.** `lemma2_ext.py` (table for q = 3, 4, 5, deficits 1..6): at q = 4 "all degrees ≤ 5" is
forced for 95 and 94, and fails at 93 (d = 6: 90 ≤ 91). Cases (iii), (iv) and the profiles in (v) were checked
by hand; case (v) itself was not enumerated.

**Risk.** 60% that every 94-piece embeds. Killer: a sporadic non-embeddable matrix in case (v). At 93 I
expect non-embeddable pieces (a degree-6 row is no longer excluded), so this route stops at 94.

---

## Proposal 3

**Title.** Non-collinearity is the same relation seen from two axes: a clique condition tying missing lines to missing points

**Wall.** 3 (exact cross-axis coupling for any search; also a source of divisibility conditions)

**Statement.** For x-values `x ≠ x'`, z-values `i ≠ j` and colour `γ`: rows `x, x'` of the z-slot `(i,j,γ)` share
a column iff columns `i, j` of the x-slot `(x,x',γ)` share a row (both say: some `y` has the four cells
`(x|x', y, i|j)` of colour `γ`). When both slots are BF-9 pieces of flag or anti-flag type, the pairs that do
NOT share are exactly the pairs inside the deficient set (`R^z_{ijγ}` = the 4 or 5 deficient rows = points of the
removed line; `C^x_{xx'γ}` = the 4 or 5 deficient columns = lines through the removed point). Hence

  `{x,x'} ⊆ R^z_{ijγ}  ⇔  {i,j} ⊆ C^x_{xx'γ}`,

so for every pair `x, x'` the graph `{ij : R^z_{ijγ} ⊇ {x,x'}}` on the z-values is a single clique of size 4 or 5
(with a star attached for flag-minus-incidence pieces), and symmetrically. The same holds for the other two
pairs of axes. Counting consequence for fixed `(x, γ)`:
`Σ_{x'} C(|C^x_{xx'γ}|, 2) = Σ_{ij : x ∈ R^z_{ijγ}} (|R^z_{ijγ}| − 1)`.

**What it would close.** Nothing alone. It converts "which lines/points are missing" into a design problem on
small sets, and adds implied constraints that link the three slot families. Example of bite: for no `(x, γ)` can
all the slots involved be anti-flags (the identity would read `190 = 4·|H|`).

**Why it might be true / work.** The first sentence is a tautology; the clique form is BF-9. Together with
(I2) of Proposal 1 (deficient sets of the two colours of a pair differ exactly on unbalanced lines) it describes
the "skeleton" of a hypothetical cube completely in terms of 4- and 5-subsets.

**Cheapest test.** Take the family `{R, C}` of a translation-type pair (see Killed, twin pairs) and check that
a consistent skeleton exists for one pair of axes; if no skeleton exists even for H94-type data, that is a kill.

**Prior-art check.** Not in the notes (they work inside one slot family). Structural in flavour; I list it
because it came out of the double count of monochromatic rectangles
(`Σ_slots Σ_cols C(deg,2)` counted from two axes).

**Evidence gathered.** Hand-checked on the four 95-types and the 96-type which pairs are non-collinear.
No computation.

**Risk.** The statement is safe (95%); the chance that it leads to a contradiction by itself is low (15%).

---

## Proposal 4

**Title.** Unconditional slot-stability inequality: `Σ_slots [X(S) + 19·(96 − |S|)] ≥ 21360`

**Wall.** 3

**Statement.** For every 0/1 20 × 20 matrix, with the notation of Proposal 1,
`X_cols-side + X_rows-side = Σ(e_1+e_0)² − 200 + 10(s+s') + δ² ≥ 9.5·(s + s') − 100`
(only integrality `t² ≥ t` and (I1) are used). Summing over the 60 slices of a box-free 20-cube and using
`ΣE_b = 1440 − ΣD_b`: `Σ over all 1140 slots of Ψ(S) ≥ 21360`, `Ψ(S) = X(S) + 19·(96 − |S|)`, average ≥ 18.74.
A 96-piece has `Ψ = 0`, a 95-piece has `Ψ ∈ {19, 21}`. Conjecture (stability constant): every C4-free
20 × 20 matrix has `X(S) ≤ κ·(96 − |S|)` with `κ ≤ 5`.

**What it would close.** With the conjecture: `ΣD_b ≥ 21360/(19+κ) ≥ 890`, i.e. the usable slack of the plain
count drops from 480 to ≤ 183 per direction without any classification (to ≤ 141 if `κ = 2`). Does not close a
wall; it is the classification-free form of Proposal 1.

**Why it might be true / work.** `X` measures how far the degree sequence is from "all 4 or 5"; deleting
incidences from a plane piece raises `X` by at most 5 per deleted incidence (worst case: empty a row).

**Cheapest test.** Maximise `X(S)/(96 − |S|)` over sub-pieces of PG(2,4) minus a flag (exact, small), then an
adversarial local search over C4-free matrices with 85–93 ones for a counterexample to `κ ≤ 5`.

**Prior-art check.** New as far as the notes go. The convexity bound alone gives only `X ≤ 24 + 16·deficit`
(rows and columns), whose constant term makes it useless here; that is why a real stability statement is needed.

**Evidence gathered.** The per-matrix inequality checked on 300 random and row-balanced matrices (never
violated, far from tight on random data). `κ` not tested.

**Risk.** Inequality: safe. Conjecture `κ ≤ 5`: 50%. Value even if true: moderate.

---

## Killed during this pass

- **Twin lemma** ("two disjoint ≥ 95-pieces cannot have equal row-degree and equal column-degree vectors",
  which would have killed the balanced regime `E = 0`): false. Witness: `S_0 = S_1` with every line moved to a
  parallel line of AG(2,4) and the four points of the removed line permuted without fixed point.
- **"(I1) alone forces s + s' ≤ 10 per slice, hence all slots exactly 95"**: false; side type `(2,−2)` has
  `s = 8` with `Σ|ρ_i+ρ_j| = 72`, so `(8,8)` slices pass (I1).
- **H95 by the aggregated LP without the forced-96 count for odd slices**: feasible, 1416 ≤ 1440
  (6 odd slices of type `(−2,1,1,1)`, even slices mixing `(2,2)-(2,2)` and `(2,−1,−1)-(2,−1,−1)`).
- **Any contradiction from degree-level first/second moments alone** (line count, (I1)–(I4), monochromatic
  rectangle count `68000 ≤ 69920`): the balanced regime (all lines 10/10, every slice Gram `20I − 4A` with `A`
  5-regular, `D_b = 480`) satisfies all of them.
- **Classification-free version of Proposal 1 via the convexity bound `X ≤ 12 + 8·deficit` per side**: the
  constant 12 per slot swamps the 480 budget.
- **Adversarial matrix test of the slice inequality** (annealing over 20 × 20 matrices with all codegrees in
  {3,4,5}, `sa_slice*.c`): vacuous; annealing never found a single feasible matrix, from random or Paley starts.
- **SDP / spectral bound on one slot** as a route: not run, but a bare eigenvalue or convexity bound gives 97,
  not 96, for a slot, so a low-level SDP starts 1% behind the combinatorial count it has to beat by 1.3%.

Time spent (your estimate, minutes): 150

Files read: tour2/BRIEF.md; explorer/box-free/upper/README.md; explorer/box-free/stability/README.md;
explorer/box-free/stability/lemma2_check.py; explorer/box-free/verify16.py (head); explorer/box-free/cube16.txt;
/mnt/project-files/box-free/neighbour-scout-dec3.md. Scripts written in this folder: ident.py, slicetypes.py,
lemma2_ext.py, sa_slice.c, sa_slice2.c, sa_slice3.c.
