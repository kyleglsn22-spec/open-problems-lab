# Can a 20 × 20 × 3 stack with 16 commonly full rows reach N ≥ 81? (exhaustive check, 2026-12-04)

Status: **computer result, awaiting internal audit.** This is the one check Kyle approved on 2026-12-03 (7:27 PM ET),
from the tournament (`../critic-report.md`, item Y2, Conjecture A of `../proposals-A-geometry.md` Proposal 1).
Nothing else on the cube was un-paused.

## Set-up

A box-free 20 × 20 × 3 stack whose 16 rows are full (5 ones per row) in all six slot matrices has, by BF-9
Lemma 1, every slot equal to an affine plane `AG(2,4)` on those 16 rows (columns = lines). Each of the 20 columns
then has exactly 4 constant cells among the 16 rows (`t` all-1 cells and `4 − t` all-0 cells), so these rows give
N = 80. A 17th–20th row is legal iff in every slot its support lies inside one parallel class of that slot's plane
(critic's reduction, checked in the critic report). It can add a constant cell at column `c*` iff there are classes
`K_1, …, K_6` (one per slot) covering all 20 columns with `c*` in all three colour-1 classes or all three colour-0
classes.

As in the critic's `six.c`: slot E01 is the standard plane with column `c` = line `c`; slots E02, E12, F01, F02, F12
use planes from a list; the column labellings are an exact cover over line choices.

## What `const17.c` does

For every plane choice (combo), every type (colour 1 or colour 0), every `c*` and every choice of the six classes,
it keeps only column options compatible with those classes and runs the exact cover. A hit means: some labelling
of some stack in the class has a 17th row with a constant cell. This covers **all** labellings, not a sample.
E02 is taken to be the standard plane or one derived plane (the automorphisms of the standard plane act on its 5
parallel classes as S₅, so all 10 derived planes are equivalent; the column relabelling this causes is a symmetry
of the problem).

## Results

| run | plane list | feasible plane choices | with a constant-cell 17th row | time |
| --- | --- | --- | --- | --- |
| `const17 0 0` | standard + 10 derived (`planes.txt`) | 41 | **0** | 6 s |
| `const17 1 1` | same | 2 | **0** | < 1 s |

Total 43 feasible plane choices, the same number the critic found. Logs: `run_c0.txt`, `run_c1.txt`.

**Without the symmetry step** (`const17 0 10`, every choice of E02 from the 11 planes, suggested by the audit): 61 feasible
plane choices (41 + 2 · 10, matching the orbit count), **0** with a constant-cell 17th row, about 7 s. Log: `run_all.txt`.
So the result does not depend on the S₅ argument below. The audit also re-derived it with its own SAT encoding (0 of 61 × 40 instances SAT).

**Outcome A (in this class):** for every stack whose 16 commonly full rows carry six planes from the standard plane
and its 10 derived planes, no 17th row has a constant cell, so N = 80 exactly. Conjecture A holds in this class,
for every labelling.

Positive controls (same code, one condition weakened): `ctrl_nocon.c` (no constant cell required) finds legal 17th
rows for all 41 choices, consistent with the known N = 80 stack having rows 17–20. `ctrl_two.c` (the constant column
needs only two of the three colour-1 classes) also finds hits for all 41. So the search does find rows when they
exist.

## Widening the plane list

- **By repeated derivation** (`mkplanes.py --widen`, `gen2.py`): nothing new. The 10 derived planes of the standard
  plane are re-derived exactly. Their own derived planes (46 distinct) share 0, 4 or 20 lines with the standard
  plane, so the closure among planes sharing ≥ 8 lines is just the 11 planes above.
- **All affine planes sharing ≥ 8 lines with the standard one** (`planes8b.c`, every subset of ≥ 8 standard lines
  completed with non-standard blocks in every way): **4,971 planes**, sharing 8 lines (4,850), 12 (120) or 20 (1).
  The list is `p8.txt.gz` (all checked to be planes; the 11 above are included). So derivation reaches only a
  small part of this family. Running `const17` over five-fold products of 4,971 planes directly is far beyond the
  approved few CPU-hours. It would need the symmetry group of the standard plane and a pairwise pre-filter. **Not
  done.**

## What this means for cap 19

It does not touch the cap-19 target (N ≤ 84) outside this class: stacks with fewer than 16 commonly full rows, or
with planes outside the 11, are untouched. It shows the N = 80 construction cannot be pushed past 80 by adding
rows in its own class.
