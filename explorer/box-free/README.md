# Box-free 2-colourings of the n × n × n cube

Alm and Miller (arXiv 2611.19635, 14 Nov 2026) study the largest cube `[n]^3` that can be coloured
red and blue with no monochromatic axis-parallel box. (Their Problem 1 is literally "determine `m(11)`", the least
number of monochromatic boxes on the 11-cube; they conjectured `m(11) = 8`. The box-free 11-cube below gives
`m(11) = 0`, which answers Problem 1 and refutes that conjecture.) A box is `{x1, x2} × {y1, y2} × {z1, z2}` with `x1 < x2`,
`y1 < y2` and `z1 < z2`.
- Alm and Miller found box-free colourings for `n ≤ 10`, and proved that every 21-cube has a monochromatic box.
- On 28 Nov 2026 a box-free 11-cube was posted with a Lean proof (github `Jac0xb/alm-miller-box-free-colorings-lean`).

## Result: a box-free 16 × 16 × 16 colouring (BF-5, 2026-11-29), so also 15
**`cube16.txt` is a 2-colouring of `[16]^3` with no monochromatic box** (same format as `cube12.txt`, lines of 256
characters). Restricting it to `[15]^3` gives a box-free 15-cube. **So the largest box-free cube has side between 16 and 20.**
- Construction: `doubling/README.md`. The 14-cube from chunk 8 (#574) turned out to be a doubled 7-cube. Doubling an
  8 × 8 × 8 array with no "affine" 2 × 2 × 2 box (`doubling/f8.json`, SAT in 0.1 s) gives the 16-cube.
- Checks: `python3 -I verify16.py cube16.txt` (brute force over all 1,728,000 boxes: 0 monochromatic; also the 15-cube;
  the Lean table equals the file; the file is the doubling of `f8.json`).
- Lean: `Lab/BoxFree/Cube16.lean`, `cube16_boxFree` and `exists_boxFree_15` (kernel `decide`, core only, axioms
  propext + Quot.sound, about 25 s).

## Result: a box-free 12 × 12 × 12 colouring (BF-3, 2026-11-29)
**`cube12.txt` is a 2-colouring of `[12]^3` with no monochromatic box.**
- Format: line `x` (0 to 11) has 144 characters, and character `12y + z` is the colour of the point `(x, y, z)`.
- Two independent programs check all 287,496 boxes and find none monochromatic:
  - `verify12.py`, a fresh brute-force checker: `python3 -I verify12.py cube12.txt` prints
    `n=12 boxes=287496 monochromatic=0 ones=864`;
  - `gsat.check`, used by the search.
- So the largest box-free cube has side **between 12 and 20**.

The colouring was found by SAT (CaDiCaL, about 35 s). The search assumes the colouring is unchanged by two symmetries:
- the diagonal shift `(x, y, z) → (x+2, y+2, z+2) mod 12`, which generates a cyclic group of order 6;
- the coordinate rotation `(x, y, z) → (y, z, x)`.

With these symmetries there are only 100 unknown bits (spec `n=12,q=12,shift=2,tflip=0,H=1,rot=1,neg=none` in
`ansatz.py`). Lean proof: `Lab/BoxFree/Cube12.lean` (`cube12_boxFree`; the kernel evaluates a bitmask checker over all 66 × 66 plane/line pairs, ~5 s). `verify12.py` also checks that the Lean `rows` table is the same colouring. In-house audit: pass (2026-11-29).

## Open helper searches (an 18-cube)

- Doubling route, k = 9: `doubling/affcc2.py`, 83 chunks of 2 cubes (`doubling/README.md`).
- Direct symmetric ansatz, n = 17, 18: `ansatz.py chunk --id 15 ... 39` (145 specs not ruled out by a 20 s pre-sweep: `logs/presweep-17-18.jsonl`
  covers the first 79 of 199 candidate specs, 54 UNSAT and dropped, 25 TIMEOUT and kept; the other 120 were not
  pre-swept and are all kept; 6 specs per chunk, 75 min). A 17-cube alone would already be new.
- The 13-cube chunks 0 to 14 are superseded by the 16-cube.

## Also found
**BF-1: a box-free 11-cube described by 9 bits.** It is invariant under `x → x+1` and `x → u·x` with `u` a
quadratic residue mod 11, acting on all three coordinates at once, and under the rotation `(x, y, z) → (y, z, x)`.
It has the form `colour(x, y, z) = M[(x−z) mod 11][(y−z) mod 11]`, where `M` has rows
`11011100010, 10110010001, 01101100011, 10000011110, 11100001100, 10001010101, 01011110100, 01111001010,
00011101110, 10100101001, 01010110011`. `python3 ansatz.py selftest` rebuilds it in under a second.

## Ruled out (SAT verdicts, no proof certificates)
None of the following symmetry types gives a box-free 12-cube or 13-cube.
- `logs/sweep_Zq_12_13.log`: all of `Z_n` acting diagonally, combined with multiplier subgroups, rotation and negation.
- `logs/sweep_fixed_points_12.log`: `Z_11` plus one fixed point and `Z_10` plus two fixed points, combined with
  multipliers and rotation.
- Jac0xb's 11-cube cannot be extended to a 12-cube by adding one new value on every axis.

## Tools
- `gsat.py`: builds the SAT instance from cell orbits under a symmetry group (union-find with colour parity).
- `ansatz.py`: named symmetry specs, helper chunks and a self-test.
- `boxsat.py`: cube-and-conquer variant (too slow on the plain `Z_12` circulant).
- `sweep.py`, `sweep2.py`, `twist.py`, `shiftsweep.py`: the sweeps above.
- Next: the same shifted-subgroup symmetries for `n = 13, 14, …` (`shiftsweep.py`, log `logs/ss.jsonl`).
