# Erdős #757: the cell (25, 23, 11) is empty, so f(25) = 15

Claim 757-12 (burst seat 3, 2026-11-29). Internal audit: pass (PR 312, merged). Follow-up 757-13: the outside
dependency removed by our own verification of I11 for n ≤ 27 (section "Removing dependency 1" below).

**Statement.** No (4,5)-set with 25 points has largest Sidon subset 14. Hence `f(25) = 15` (the upper bound
comes from the separated union of a 14-point set with `h = 8` and an 11-point set with `h = 7`), and
Conjecture A (`9τ ≤ 3n + m`, `IDEAS.md` card 1) holds for every (4,5)-set with at most 27 points.

**Dependencies (stated exactly).**
1. Inequality B = I11, `11τ ≤ 3n + 2m`, on the abstract class C (linear, F7-free, `e(S) ≤ |S| − 2`) for at most
   24 vertices (for the A statement: up to 27). This is an **outside computer proof** (hturcotte1/Erdos-757,
   certificates L007–L013, MIT licence) that **this lab has not audited**. It is used (a) for the reduction below,
   (b) in every recursion step (components have slack ≥ 0), (c) for the degree bound ≤ 4.
2. Henning–Yeo: the Lean `theorem6` (`Lab/HenningYeo`) gives `17τ ≤ 4n + 4m + hE` (hE = isolated edges); on a
   connected member of C this implies the guard `17τ ≤ 5n + 3m` used by the engine (since `m + hE ≤ n` there).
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

**Removing dependency 1 (claim 757-13, done).** `verify_i11.py` checks I11 on C size by size, n = 3, …, 27: every
cell with negative slack, `m ≤ n − 2` and the Henning–Yeo guard must be empty. A smallest violator X has slack
`s ≤ −1`; deleting a vertex of maximum degree `d` leaves total slack `s + 8 − 2d` (if τ drops) or `s − 3 − 2d < 0`
(if not), so `d ≤ 3` and `D = 3` covers every violator. The recursion inside uses I11 only below the size being
checked, which earlier sizes of the same run verified. Result (`results/verify_i11_n3_27.log`): **all 54 negative
cells for n ≤ 27 are empty**, so I11 holds on C for n ≤ 27 by our own computation, and f(25) = 15 and
"Conjecture A for n ≤ 27" depend only on our code and our Lean Henning–Yeo. Run time: under a minute for n ≤ 25 once
the (25,23,11) cells exist, about 1 h for n = 26, 27 together. n = 28 is also verified (5 cells,
`results/verify_i11_n28.log`); since every Conjecture A cell at n = 28 violates B, A holds up to 28 points.
n = 29 and n = 30 are verified too (claim 757-14; 8 and 7 cells, `results/verify_i11_n29.log`,
`results/verify_i11_n30.log`, per-cell timings in `results/verify_i11_n29_30_trace.log`). Every A-violating cell with
n ≤ 30 other than (25,23,11) violates B, so **Conjecture A holds for every (4,5)-set with at most 30 points.** The
cost sits in the τ-unchanged D = 3 chain below the top cell: (26,18,10,3) 29,056 classes (45 min), (27,21,11,3)
4,553, (28,20,11,3) 4,498 (2.9 h), (29,23,12,3) 45 (3.3 h, mostly the extension step), and the top cells
(29,27,13,3) and (30,26,13,3) are then empty in seconds. Command: `CELLS=<dir> NPROC=4 python3 verify_i11.py 29 30`
(about 9 h on 4 cores, peak about 5 GB, reusing the n ≤ 28 cells).

**Notes from the audit.** `results/cells_index.txt` also lists 27 cells that `(25,23,11,4)` does not use (left over
from the cross-check run in the same directory, e.g. `(23,21,10,4)`); the SHA prefixes hash whole files including the
INFO line with timings, so compare class counts, not hashes. `realise_saturated.py` prints identical node/prune counts
for several classes because they are genuinely identical: the search dies inside the same 8-point configuration Q8
in each class (see `../census/Q8.md`), and the search tree up to that point is the same.
