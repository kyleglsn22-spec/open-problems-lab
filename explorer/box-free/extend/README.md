# Can a doubled cube grow? (notes, computer experiments only)

Status: experiments, **no claim**. Every "fails" below is an UNSAT verdict for the sampled colourings only, not a proof
about all of them.

**Question.** Our 14- and 16-cubes are *doubled* cubes (`../doubling/`): `c(x,y,z) = f(x mod k, y mod k, z mod k) +
[x≥k] + [y≥k] + [z≥k]` for an affine-box-free `f` on `[k]^3`, `k = 7, 8`. BF-6 says doubling alone stops at 16. Can a
doubled cube be the *core* of something bigger, by adding new values on some axes (new cells free, old cells kept)?
An `(a,b,c)` extension gives a box-free `(2k+a) × (2k+b) × (2k+c)` colouring.

## Balance of the 16-cube (`balance.py`)

Every line of `../cube16.txt` has exactly 8 ones, so the slot-matrix total is the smallest possible (14,336); the
largest slot matrix has 64 ones against the Zarankiewicz limit `z(16) = 67`, and the average slot uses 89% of
`z(16)`. The counting bound (`../upper/README.md`) needs an average of 98.7% at 20, 97.2% at 19, 94.1% at 18 and
91.9% at 17.

## Extensions (`ext.py`, `cube_ext.py`, `grow7.py`)

`grow7.py SEED a,b,c N` draws `N` affine-box-free `k`-blocks (`K=7` or `K=8` in the environment; random assumptions
on 12 cells) and asks CaDiCaL whether the doubled cube extends by `(a,b,c)`; each extension found is written to `ext_SEED_IT_a-b-c.txt` (x-major, z fastest).

| core | extension | result (samples) | gives |
| --- | --- | --- | --- |
| doubled 16 (`cube16.txt`) | (1,0,0), (2,0,0) | SAT | 16×16×18 |
| doubled 16 (`cube16.txt`) | (3,0,0) | UNSAT (1.5 s) | |
| doubled 16 (`cube16.txt` + 30 random 8-blocks) | (1,1,0) | **UNSAT every time** (< 1 s each) | |
| doubled 16 (`cube16.txt`) | (1,1,1) | UNSAT | |
| doubled 10, 12 (k = 5, 6) | (1,1,0), (2,0,0) | SAT (6 samples each) | |
| doubled 14 (k = 7) | (1,1,1), (2,1,0), (3,0,0) | SAT (5 samples) | 15-cube etc. |
| doubled 14 | (2,2,2) | SAT (2 samples, 5 s) | **a 16-cube that is not a doubled cube** (`cube16_nondoubled.txt`: brute-force box-free; 0 complementary slice pairs on two axes, 7 on the third) |
| doubled 14 | (3,2,2), (4,2,2) | SAT (3 + 2 samples) | 17×16×16, 18×16×16 |
| doubled 14 | (3,3,0), (3,3,2), (3,3,3) | **UNSAT every time** (3 samples each, 40–150 s) | |
| non-doubled 16 (`cube16_nondoubled.txt`) | (1,0,0) | SAT on one axis, UNSAT on the other two | |
| non-doubled 16 | (1,1,0), (1,1,1) | UNSAT (all axis choices) | |
| doubled 12 (k = 6) | (4,4,4) | SAT (1 sample, 73 s) | another 16-cube |
| doubled 12 | (5,5,5) | UNSAT (1 sample, 1,401 s); a second sample did not finish in 28 min | |
| doubled 10 (k = 5) | (6,6,6) | UNSAT (1 sample, 60 s) | |

`joint.py 8 1,1,0` (all 8-blocks at once, `f` free) did not finish in 25 minutes.

**Where the (1,1,0) obstruction lives.** `shrink.py cube16.txt 1` greedily drops slices while the extension stays
UNSAT: for `cube16.txt` it stays UNSAT using only 5 of the 16 z-layers (all 16 x and y values kept), with 5 distinct
z-residues. Adding a function of z keeps a block affine-box-free, so the general question reduces to: for every
affine-box-free `g` on `[8]×[8]×[d]`, can `g(x mod 8, y mod 8, z) + [x≥8] + [y≥8]` on `16×16×d` gain a new x and a new
y value? `joint2.py d` asks this for all `g` at once: SAT (some `g` extends) for `d = 2, 3, 4` in seconds; `d = 5, 6`
did not finish in 28 minutes. So a proof of rigidity for all 8-blocks would need `d ≥ 5` and a smarter search.

## Reading

- The doubled 16-cube is **rigid** (sampled: ours plus 30 random 8-blocks; the all-8-blocks `joint.py` instance is open): it cannot gain a new value on two axes at once, so no 17-cube contains it.
- The doubled 14-cube is flexible up to `+2` on every axis (another route to 16), and even `+4` on one axis, but in the
  samples never `+3` on two axes. So "start from a doubled cube and grow" also seems to stop at 16, a second
  independent sign for the working conjecture that 16 (maybe 17) is the truth. A 17-cube, if it exists, has no
  doubled 14- or 16-cube inside it (sampled evidence only).
- Open: a proof of the `(1,1,0)` rigidity for all 8-blocks (the `joint.py` instance), and why two axes at `+3` fail
  for 7-blocks.

## The corner column (idea from the idea seat, Dec 1)

Write `K(z)` for the corner cell (new x, new y, z). If `K(z₁) ≠ K(z₂)`, the boxes through the corner on layers
`z₁, z₂` impose nothing; all the corner pressure comes from layers where `K` has the same colour.

| test | result |
| --- | --- |
| `joint3.py 3 aff 000` (all 8×8×3 blocks, `K` constant on 3 layers) | SAT (11 s), so 3 same-colour layers do not block |
| `perf.py 3` (`cube16.txt`, 20 random 3-layer sets × 2 colours) | SAT 40 / 40 |
| `perf.py 4` (`cube16.txt`, 20 random 4-layer sets × 2 colours) | **UNSAT 40 / 40** |
| `perf2.py 4 20` (20 random 8-blocks, 5 random 4-layer sets each) | **UNSAT 100 / 100** |
| `joint4.py 4 aff 0000` (all blocks, `K` ≡ 0 on 4 layers; with and without `sb` symmetry breaking) | did not finish in 2 h |
| `joint3.py 4 aff 1000` | SAT (5 s) |

**Conjecture C4.** For every affine-box-free `g` on `[8]×[8]×[4]`, the `16×16×4` colouring
`g(x mod 8, y mod 8, z) + [x≥8] + [y≥8]` has no extension by one new x value and one new y value with `K` constant. (`joint4.py` encodes `K ≡ 0`; `K ≡ 1` follows by complementing `g`, which keeps it affine-box-free and keeps box-freeness.)

**C4 implies rigidity for every doubled 16-cube.** Pick one layer from each of any 7 (or all 8) residue classes of z. Two
colours on 7 corner cells give 4 of one colour; restricted to those 4 layers the cube is of the C4 form (`g = f + h(z)`
is affine-box-free), so no (1,1,0) extension exists. Status: C4 is supported by 140 / 140 sampled tests, and **`c4chunk.py` found all 512 cubes UNSAT** (Dec 1, about 33 CPU-hours; logs `../logs/c4-chunk-*.jsonl`): computer-verified, no DRAT certificates yet.

`joint4.py ... sb` breaks symmetry soundly: swapping `x ↔ x+8` for one residue flips one x-slice of `g`, so
`g(r,0,0) = 0` and `g(0,s,0) = 0` may be assumed; permuting residues `r, s ≥ 1` then allows double-lex order on the
rows and columns of the matrix with entries `(g(r,s,z))_z`.
