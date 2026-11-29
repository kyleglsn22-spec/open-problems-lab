# Erdős #757: the cell (25, 23, 11) is empty, so f(25) = 15

Claim 757-12 (burst seat 3, 2026-11-29). Internal audit pending.

**Statement.** No (4,5)-set with 25 points has largest Sidon subset 14. Hence `f(25) = 15` (the upper bound
comes from the separated union of a 14-point set with `h = 8` and an 11-point set with `h = 7`), and
Conjecture A (`9τ ≤ 3n + m`, `IDEAS.md` card 1) holds for every (4,5)-set with at most 27 points.

**Dependencies (stated exactly).**
1. Inequality B = I11, `11τ ≤ 3n + 2m`, on the abstract class C (linear, F7-free, `e(S) ≤ |S| − 2`) for at most
   24 vertices (for the A statement: up to 27). This is an **outside computer proof** (hturcotte1/Erdos-757,
   certificates L007–L013, MIT licence) that **this lab has not audited**. It is used (a) for the reduction below,
   (b) in every recursion step (components have slack ≥ 0), (c) for the degree bound ≤ 4.
2. Henning–Yeo, `17τ ≤ 5n + 3m` on linear F7-free graphs: Lean-checked in this lab (`Lab/HenningYeo`), used as a guard.
3. Everything else is our own code, run here: `ext.cpp`, `engine.py` (no outside code was run; outside cell lists
   were read as data for the cross-check only).

**Reduction (paper).** A 25-point set with `h = 14` has `τ = 11`; B at 25 points (outside, n ≤ 27) forces
`m ≥ 23`, and `m ≤ n − 2`, so `(n, m, τ) = (25, 23, 11)`. Such a set violates A. A is additive over components and
holds below 25 points (for `n ≤ 24` no triple `(n, m, τ)` with `m ≤ n − 2` violates A while satisfying B, simple
arithmetic, so B gives A there), so the hypergraph is connected. Deleting a vertex of degree `d`
leaves `(24, 23 − d, τ')` with `τ' ≥ 10`, and B at 24 points gives `110 ≤ 72 + 2(23 − d)`, so `d ≤ 4`.
So it is a member of `cell(25, 23, 11, 4)`: connected members of C with those parameters and maximum degree ≤ 4.

**Computation.**
- `engine.py` computes `cell(n, m, t, D)` up to isomorphism by deleting a vertex `w` of maximum degree `d`: `X − w`
  is a disjoint union of members of smaller cells of total slack `S' = 3(n−1) + 2(m−d) − 11τ(X−w)`; `ext` (C++,
  canonical forms by nauty 2.8.8) adds `w` back in every possible way (`d` disjoint pairs, endpoints of degree ≤ d−1,
  τ test via maximum independent sets) and keeps connected members of C (linearity, F7 test, sparsity in the
  Hall form). Every cell is computed by this recursion down to a single edge; no direct enumeration.
- Result (`results/engine_run_25_23_11.log`, 3.0 h wall on 4 cores, 180 cells): `cell(25,23,11,4)` has exactly
  **6** classes (`results/cell_25_23_11_D4.txt`). Branch d = 3 (15,429 inputs) gives none; branch d = 4 (67 inputs)
  gives 172 labelled hits, 6 classes.
- `realise_saturated.py`: each of the 6 is **not realisable** (`results/realise_25_23_11.txt`). Since `m = n − 2`,
  a realisation has every interior point the middle of exactly one progression; the script backtracks over the
  middle of each edge and prunes a branch only when a forbidden relation (two equal points, an extra 3-AP, or
  `x_a + x_d = x_b + x_c` on four distinct points) is forced by the equations chosen so far, each confirmed by an exact
  rational row-space test. About 1,000 nodes per class.

**Validation.**
- `crosscheck.py`: the engine reproduces **all 144** published outside cell lists of hturcotte1/Erdos-757 L014
  exactly (same sets of canonical forms; `results/crosscheck_outside.log`, `SUMMARY equal=144 different=0`), including
  their largest lists (949,522 and 799,342 classes), `(23,21,10,3)` empty (their f(23) = 14 certificate) and the
  699-class control `(23,21,10,4)`. One bug in our filler enumeration was found by this cross-check and fixed before
  the run (it lost pair sets when a filler pair had a smaller index than a covering pair).
- `realise_saturated.py` on `cell(14,12,6,4)` (11 classes, `results/realise_14_12_6_control.txt`) accepts exactly
  9 classes, which are exactly the classes of our ten known 14-point record sets (`slack/blocks.py`, 10 sets, 9 classes),
  and rejects the other 2. It also accepts Ma–Tang's set under a random relabelling.
- `results/cells_index.txt`: every cell file of the run with class count and SHA-256 prefix (the files themselves,
  536 MB, are not committed; rerun `engine.py` to regenerate).

**Reproduce.** `sudo apt-get install libnauty-dev`, then
`g++ -O2 -o ext ext.cpp -lnauty && CELLS=out/cells NPROC=4 python3 engine.py 25 23 11 4` (about 3 h on 4 cores,
peak memory about 4 GB), then `python3 realise_saturated.py out/cells/cell_25_23_11_D4.txt`.
Cross-check: `python3 crosscheck.py <dir with the outside cell_*.txt files>`.

**Removing dependency 1.** Re-verifying I11 for `n ≤ 24` with this engine (the negative-slack cells are empty)
would make the result depend only on our own code. Planned as helper chunks.
