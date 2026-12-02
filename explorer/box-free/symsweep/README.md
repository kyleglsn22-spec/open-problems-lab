# Which symmetries can a box-free 17- or 18-cube have? (solver sweep)

Status: computer search, SAT verdicts with no proof certificates, **no claim of non-existence of a 17-cube**.

**Why prime order is enough.** If a box-free colouring has any non-trivial symmetry `h`, then some power of `h` has
prime order and is also a symmetry. So "no box-free n-cube has a symmetry of prime order" would mean "every box-free
n-cube is asymmetric". The symmetries of the problem are the group `(S_n ≀ S_3) × Z_2`: permute the values on each
axis, permute the three axes, and optionally swap the two colours.

**Class representatives** (`sweep.py classes(n)`; up to conjugacy, which maps colourings to colourings):

- `A(p; k1,k2,k3; e)`: every axis maps to itself; axis `i` is moved by `k_i` disjoint `p`-cycles (the other values
  fixed); `e = 1` also swaps colours (only for `p = 2`, since a colour swap has order 2). Conjugating by permutations of
  each axis puts each axis permutation in this standard form, and permuting axes sorts `k1 ≥ k2 ≥ k3`.
- `B`: `(x,y,z) ↦ (y,z,x)` (`p = 3`). Every element whose axis part is a 3-cycle and has order 3 is conjugate to it.
- `C(k; e)`: `(x,y,z) ↦ (y,x,g(z))` with `g` = `k` transpositions on `z` (`p = 2`). Every order-2 element whose axis
  part is a transposition is conjugate to one of these.

For each class `gsat.py` ties cells in the same orbit together (with a colour swap where `e = 1`) and asks CaDiCaL
1.5.3 (PySAT) for a box-free colouring, with a 300 s cap: `python3 sweep.py N 300 1 symN.jsonl` (resumable).
`INCONSISTENT` = some cell would have to equal its own complement (a colour-swapping symmetry that fixes a cell).

## n = 17 (complete: all 440 classes, `sym17.jsonl`)

| type | impossible (INCONSISTENT) | no colouring (UNSAT) | unresolved (TIMEOUT at 300 s) |
| --- | --- | --- | --- |
| `A`, p = 2, no colour swap | | 151 | 13 |
| `A`, p = 2, colour swap | 165 | | |
| `A`, p = 3 | | 50 | 5 |
| `A`, p = 5 | | 17 | 2 |
| `A`, p = 7 | | 8 | 1 |
| `A`, p = 11, 13 | | 6 | |
| `A`, p = 17 | | 1 | 2 |
| `B` (axis rotation) | | | 1 |
| `C` (axis swap), no colour swap | | | 9 |
| `C`, colour swap | 9 | | |
| **total** | **174** | **233** | **33** |

So 407 of the 440 prime-order symmetry types are ruled out for a box-free 17-cube (solver verdicts). Many are easy:
a symmetry that moves only one axis and fixes colours makes two slices identical, and an 17 × 17 two-coloured slice
always contains a monochromatic rectangle; at odd n every colour-swapping involution fixes a cell. The 33 unresolved
types are the 17-cycle "rolling table" `(1,1,1)` and `(1,1,0)` (289 unknowns, also open in the earlier helper runs:
`n=17,q=17,shift=1,H=1` timed out at 750 s), a few strong p = 3, 5, 7 types, and weak involutions and the axis
rotation and swaps (about 1,650 to 2,600 unknowns, barely smaller than the full problem).

## n = 18 (partial, `sym18.jsonl`)

Classes are done in increasing order of unknowns; see the log for the current counts. Open there, among others: the
colour-swapping involutions with 9 transpositions on one axis, i.e. doubling along a single axis (BF-6 rules out
doubling along all three axes, not one).

## Related: the rolling table at other sizes

`c(x,y,z) = M[(x−z) mod n][(y−z) mod n]` (the form of Jac0xb's 11-cube) is SAT within a second for every
`n = 3, …, 11`, but no answer in 5 min at 12 and in 2 h at 13 and 15 (run twice).
