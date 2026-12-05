# Near-perfect C4-free 20 × 20 pieces embed in PG(2,4) (stability at Z − 1)

Status: **hand proof, internal audit PASS (PR #4582).** Literature check for prior statements of the 95 case still to do before outreach. Part of the cap-19 route for box-free cubes
(`../upper/README.md`). Chosen by Kyle on 2026-12-03 from the neighbour-problem scout.

## Result

**Theorem.** Every C4-free 20 × 20 0/1 matrix with at least 95 ones embeds in `PG(2,4)`: after permuting rows
and columns it is the incidence matrix of the plane with one point and one line removed, with some ones
(possibly none) deleted. More precisely, a matrix with exactly 95 ones is one of

- `PG(2,4)` minus a point `P` and a line `ℓ` with `P ∉ ℓ` (an anti-flag), or
- `PG(2,4)` minus a flag `P ∈ ℓ` (96 ones) with one more incidence deleted.

With 96 ones it is `PG(2,4)` minus a flag. That case is Damásdi–Héger–Szőnyi ("The Zarankiewicz problem,
cages, and geometries", Ann. Univ. Sci. Budapest. 56 (2013), Cor. 3.19 (3.3), n = 4, c = 4); the proof below
re-derives it without using their result. The 95 case is, as far as we know, new.

The same proof works for `(q² + q) × (q² + q)` matrices with `Z − 1 = q³ + 2q² − 1` ones and any `q ≥ 3`, with
"embeds in a projective plane of order q" in place of `PG(2,4)`, **provided** Lemma 2 below holds for that `q`
(checked numerically for 3 ≤ q ≤ 13; a general proof is still to be written). At `q = 2` it is false: a SAT
search (`z95.py 2 1`) finds 6 × 6 C4-free matrices with 15 ones and a row of degree 4.

## Proof (q = 4)

`M` is C4-free 20 × 20 with at least 95 ones. Rows are "points", columns are "lines"; two rows share at most one
column, and two columns share at most one row. For a set of rows we write `k_j` for the number of its ones in
column `j`.

**Lemma 1 (affine block).** Any 16 rows carry at most 80 ones, with equality only if those rows, with all 20
columns, form the affine plane `AG(2,4)` (each column meets them in exactly 4 rows).
*Proof.* Two of the rows share at most one column, so `Σ_j C(k_j, 2) ≤ C(16, 2) = 120`. If the rows carry
`S ≥ 80` ones, convexity gives `Σ_j C(k_j, 2) ≥ 20·C(4, 2) = 120` already at `S = 80` (and more above), so
`S ≤ 80`, and at `S = 80` every `k_j = 4` and every pair of the 16 rows shares exactly one column: a
2-(16, 4, 1) design, i.e. an affine plane of order 4, which is unique. ∎

**Lemma 2 (no degree above 5).** Every row and every column of `M` has degree at most 5.
*Proof.* Let row `x` have degree `d ≥ 6`. The other rows on the `d` columns through `x` are all distinct (two
of them on different columns through `x`, if equal, close a C4 with `x`), so those columns carry at most
`d + 19` ones. The other `20 − d` columns carry at least `95 − 19 − d = 76 − d` ones, inside the 19 rows other
than `x`. In that `19 × (20 − d)` block two columns share at most one row, so `Σ_rows C(r_i, 2) ≤ C(20 − d, 2)`,
while convexity bounds the left side below by its value at the most balanced row sums:

| d | columns left | ones at least | balanced row sums (19 rows) | min Σ C(r,2) | C(20−d, 2) |
| --- | --- | --- | --- | --- | --- |
| 6 | 14 | 70 | 13 × 4, 6 × 3 | 96 | 91 |
| 7 | 13 | 69 | 12 × 4, 7 × 3 | 93 | 78 |
| 8 | 12 | 68 | 11 × 4, 8 × 3 | 90 | 66 |
| 9 | 11 | 67 | 10 × 4, 9 × 3 | 87 | 55 |

and the gap only widens for `d = 10, …, 20` (checked; see `lemma2_check.py`). Columns: transpose. ∎
(At `d = 5` the same count gives 99 ≤ 105, no contradiction, as it must be.)

**Lemma 3 (sixteen full rows).** If at least 16 rows have degree 5, then `M` embeds as stated.
*Proof.* Those 16 rows carry 80 ones, so by Lemma 1 they form `AG(2,4)`, the 20 columns being its 20 lines,
in 5 parallel classes of 4. The other 4 rows carry at least 15 ones. A row outside the affine block meets
columns that pairwise share no affine row (two lines through a common affine point `p` would close a C4 with
row `p`), i.e. pairwise parallel lines, so it lies inside one parallel class and has at most 4 ones; two such
rows share at most one column. If two of the 4 extra rows lie in the same class they carry at most `4 + 1 = 5`
ones together and all four at most 13 < 15. So they lie in four distinct classes with sizes `4, 4, 4, 3` (95
ones) or `4, 4, 4, 4` (96 ones). Each is the ideal point of its class, minus at most one incidence. Adding the
fifth ideal point and the line at infinity gives `PG(2,4)`; the removed pair (fifth ideal point, line at
infinity) is a flag. ∎ The same holds with columns in place of rows.

**Lemma 4 (what is left).** By Lemma 2 all column degrees are at most 5. If `a` columns have degree 5 then
`95 ≤ 5a + 4(20 − a) = 80 + a`, so `a ≥ 15`. If `a ≥ 16`, Lemma 3 (columns) finishes. Otherwise `a = 15`, the
other 5 columns have degree exactly 4 ("deficient"), and `M` has exactly 95 ones.

**Lemma 5 (fifteen full columns).** If exactly 15 columns have degree 5 and 5 have degree 4, `M` embeds as stated.
*Proof.* Let `F` be the 15 full columns and `k_r` the number of ones of row `r` inside `F`. Then
`Σ_r k_r = 75`, and two columns of `F` share at most one row, so `Σ_r C(k_r, 2) ≤ C(15, 2) = 105`. Convexity
over 20 rows gives `Σ_r C(k_r, 2) ≥ 15·C(4,2) + 5·C(3,2) = 105`. So equality holds: 15 rows have `k_r = 4`,
5 rows have `k_r = 3`, and every two columns of `F` share exactly one row.

Read this dually: the columns of `F` are 15 "points", the rows are 20 "lines" (15 of size 4, 5 of size 3), every
two points lie on exactly one line, every point lies on 5 lines. At a point, the lines through it cover the
other 14 points, so `3a + 2b = 14` with `a + b = 5`: every point lies on exactly one line of size 3. The five
3-lines therefore partition the 15 points. Add one new point `∞` to each 3-line: now 16 points, 20 lines of
size 4, and every two points on exactly one line (a point and `∞` share its unique 3-line; two 3-lines were
disjoint and now meet only in `∞`). That is `AG(2,4)`; the rows are its lines, and the five rows with
`k_r = 3` are the five lines through `∞`, one in each parallel class.

A deficient column `d` is a set `S` of 4 rows, and two of them share no column of `F` (C4-free), so as affine
lines any two rows of `S` are parallel or meet only in `∞`. If `S` contains two lines through `∞` from
different classes, every other member must pass through `∞` too, so `S` is 4 of the 5 lines through `∞`.
Otherwise `S` has at most one line through `∞` and the rest parallel to it (or all pairwise parallel), so `S`
lies in one parallel class, which has exactly 4 lines: `S` is a whole class. Two deficient columns share at
most one row, so at most one of them is of the first kind (two 4-subsets of a 5-set share 3), and no class is
used twice. Two cases:

- the five deficient columns are the five parallel classes: they are the five ideal points, and `M` is
  `PG(2,4)` minus the affine point `∞` and the line at infinity, an anti-flag;
- four classes plus 4 of the lines through `∞` (missing `L`): those four columns are four ideal points, the
  fifth column is the point `∞` minus its incidence with `L`, and `M` is `PG(2,4)` minus a flag (the fifth
  ideal point and the line at infinity) minus the incidence `(∞, L)`. ∎

Lemmas 2–5 cover every case, which proves the theorem. ∎

## Computer cross-checks (`z95.py`, `z95b.py`, `check.py`; not needed for the proof)

These were set up before the hand proof of Lemma 5 was found; they check the encodings against it.

| q | file / run | question | result |
| --- | --- | --- | --- |
| 2 | `z95.py 2 1`, `2 2` | counterexamples at q = 2 | SAT (q = 2 is degenerate; Lemma 2 fails) |
| 3 | `z95.py 3 1` | a row of degree ≥ 5 in a 12 × 12 with 44 ones | UNSAT, 781 s (agrees with Lemma 2 at q = 3) |
| 3 | `z95.py 3 2` | maximal, Lemma 4 degrees, a row with two ones in deficient columns | UNSAT, 38 s |
| 3 | `z95b.py 3` | same, stated exactly (T ≤ q) | UNSAT, 5 s |
| 4 | `z95.py 4 *`, `z95b.py 4` | the q = 4 versions | stopped unfinished after 1–2 h once the hand proof was found |

All solver verdicts are from CaDiCaL 1.9.5 via PySAT, no proof certificates. `check.py` re-checks any matrix the
solver prints.

## What it gives the cube (cap 19)

In the cap-19 reduction (`../upper/README.md`), `S₃(20) ≥ 570` splits into Case I (some slot matrix of a
20 × 20 × 3 stack has 96 ones) and Case II (all six slot matrices have exactly 95). By the theorem, in Case II
every slot is now known exactly: `PG(2,4)` minus an anti-flag, or minus a flag and one incidence. So Case II
becomes a finite question about laying six such plane pieces on one 20 × 20 grid in the sunflower pattern
described there. Setting that up and solving it is the next step. Case I still allows the other five slots to
have 90–96 ones, so it is not closed by this.

## Literature check (2026-12-03, after audit)

No earlier statement of the 95 case was found. Nearest work: Damásdi–Héger–Szőnyi (the 96 case and the
`c ≤ n + 1` embedding of (3.3)); Metsch-type stability for C4-free bipartite graphs of size `q² + q + 1`, large q
(remarked in He–Ma–Yang, arXiv 1912.00986); Firke–Kosek–Nash–Williford (arXiv 1201.4912) for non-bipartite C4-free
graphs on `q² + q` vertices. Searched with general web search only; a library search could still turn something up.

## Next step in progress: Case II with one slot pinned (`pg.py`, `case2.py`)

`pg.py` builds `PG(2,q)` (q = 3, 4), its collineation group (orders 5,616 and 120,960; flag stabiliser 108 and
1,152) and the 95-type pieces up to symmetry: the anti-flag piece and three flag-minus-incidence types (orbits of the
flag stabiliser on incidences), four in all. `case2.py Q TYPE` asks for three slices whose six slots are C4-free with
`Z − 1` ones each, the colour-1 slot of slices 0 and 1 pinned to piece `TYPE` (no loss: relabel slices, colours,
rows and columns). UNSAT for all four types at q = 4 would close Case II. Runs and results go in `logs/case2_*`.

**Result so far (negative):** even the q = 3 calibration (12 × 12, all six slots at 44) gave no answer for any of
the four pinned types within 30 minutes (CaDiCaL 1.9.5, one core each). So plain SAT does not reach Case II even with
one slot pinned; q = 4 was not run. A proof will need more structure. One fact for later: in Case II each row's total
slot deficiency `Σ_slots (5 − degree)` is even (the six slot degrees of a row sum to `20 + 2·(constant cells in the
row)`), and likewise for columns.

## Follow-ups (2026-12-04)

- **BF-11** (`BF94.md`): the theorem extends to 94 ones (plane minus a flag and two incidences, or minus an anti-flag
  and one incidence), and is sharp: a 93-one C4-free matrix with a row of degree 6 does not embed.
- **BF-10** (`../cube95/README.md`): no box-free 20-cube has all 1,140 slot matrices at 95 or 96 ones.
