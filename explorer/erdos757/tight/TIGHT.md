# Abstract versus real near-tight structures (Erdős #757, rule A)

Rule A says 9τ ≤ 3n + m for every (4,5)-set, where n is the number of points, m the number of 3-term progressions and
τ = n − (largest Sidon subset). It would make 5/9 the exact answer. Our computations work with **class C**: linear
3-graphs with no Fano plane F7 and e(S) ≤ |S| − 2 for every vertex set S. Every progression hypergraph of a (4,5)-set
is in C, but not conversely. This note asks **which extra rules separate C from the real structures** where rule A is
tight or nearly tight. Those rules are what a proof of A by forbidden configurations would need.

## Method

- **Classes.** For each cell (n, m, τ) with A-slack 3n + m − 9τ ∈ {0, 1, 2}, `../cell25/engine.py` lists every
  connected abstract class in C up to isomorphism. The list is complete because I11 holds for n ≤ 30 (757-13, 757-14)
  and the degree bound D is large enough. Disconnected tight structures are unions of tight components, so connected
  ones suffice.
- **Realisability.** `tight.py` tests each class exactly, in any order. A class is REAL if some middle choice gives
  a generic point with no forced collision, no forced extra progression and no forced 4-point sum. Coincidences are
  found mod p and confirmed by exact rational row-space tests.
- **Bad classes.** A class that is not realisable is **MONO-BAD** if every middle choice is killed by:
  - a shared middle,
  - a forced collision x_p = x_q,
  - a forced 4-point sum x_a + x_d = x_b + x_c, or
  - a forced progression that shares two points with an edge.

  These kills persist when more progressions are added, so a MONO-BAD configuration cannot sit inside the
  progressions of *any* (4,5)-set, induced or not. Otherwise the class is INDUCED-BAD: it fails only because some
  extra progression is forced.
- **Minimal patterns.** Each MONO-BAD class is shrunk by edge deletion to an edge-minimal MONO-BAD pattern.
- **Certificates.** `cert.py` writes a Q8-style certificate. For each of the 3^m middle choices it gives either a
  shared middle, or exact integer multipliers that combine the chosen equations into the forbidden relation.
  `verify_certs.py` re-checks every certificate independently, with integers only, by enumerating all choices.

## Results

**1. Exactly tight structures need only Q8.** The cells with A-slack 0 and n ≤ 28 that are non-empty in C are
(14,12,6), (21,18,9), (23,21,10) and (28,24,12). In all four, the realisable classes are exactly the Q8-free ones:

| Cell | Classes in C | Realisable | Not realisable | All bad ones contain |
|---|---|---|---|---|
| (14,12,6) | 11 | 9 | 2 | Q8 |
| (21,18,9) | 12 | 0 | 12 | Q8 |
| (23,21,10) | 699 | 0 | 699 | Q8 |
| (28,24,12) | 56 | 0 | 56 | Q8 |

So for every tight structure up to 28 points, "C + no Q8" is the same as "real". The (28,24,12) row comes from
`tight_big.py`: D = 4 is complete there, since its I11 slack is 0, and the run took 8 min with the cached sub-cells;
see `results/tight_28_24_12.log`. The next tight cell, (30,27,13), was not finished. Its D = 3 branch needs sub-cells
with millions of classes (for example (17,12,6,3) has 3.9 million), and the run passed 10 GB of memory on our
16 GB machine.

**2. Slack 1 needs eight patterns.** The cells (10,7,4), (12,10,5), (17,13,7) and (19,16,8) hold 1,192 classes. Of
these, 205 are not realisable, and every one contains one of these 8 patterns:
- Q8 = P8.1;
- P9.2 (9 points, 7 edges);
- P10.1 (10 points, 7 edges);
- P12.96 to P12.100 (12 points, 10 edges each).

P10.1 does most of the work: 125 of the 205. (24,19,10) is empty. (21,19,9), with 34,831 classes, was not scanned: it would take about 12 h at our rate, and it is a slack-1 cell, so it does not bear on A′.


**3. Slack 2 adds P9.1, P10.4 and P10.5** (cells (8,5,3), (10,8,4), (15,11,6) and (17,14,7): 7,487 classes, 752 bad).
The cell (19,17,8) has 785,127 classes and was not scanned. The first bad class we hit there shrinks to P10.3,
another pattern from the census below. (13,8,5) and (20,14,8) are empty.

**4. No class was INDUCED-BAD.** Every unrealisable class we met fails for monotone reasons: shared middles,
collisions or 4-point sums. All 119 certificates below use only those three kinds of kill; none needed the
"progression sharing two points" rule. That rule stays in `cert.py` and `verify_certs.py`, so later certificates may use it.

**5. There is no short universal list.** `census_min.py` scans *all* connected members of C up to 12 points and keeps
every edge-minimal MONO-BAD configuration (`minimal_list.txt`, logs in `results/census_minimal_*.log`):

| Points | 3–7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|
| Connected members of C | 9 | 12 | 70 | 517 | 6,516 | 114,048 |
| MONO-BAD | 0 | 1 | 6 | 35 | 393 | 6,423 |
| Minimal MONO-BAD | 0 | 1 (Q8) | 2 | 5 | 11 | 100 |

Every one of the 119 has a certificate that passes (`results/certs_all.log`). Every pattern in results 1 to 3 is in
this list. All 11 patterns at 11 points are saturated (m = n − 2). The count roughly doubles from 8 to 11 points and
then jumps to 100 at 12.

## What this means for a proof of A

Real progression hypergraphs are Q8-free members of C. So rule A follows from a purely combinatorial statement:

> **A′.** Every Q8-free member of C satisfies 9τ ≤ 3n + m.

The data support A′ strongly:

- **A′ holds for n ≤ 30.** By 757-13 and 757-14, the only A-violating cell of C with n ≤ 30 is (25,23,11). All 6 of
  its classes contain Q8 (`../census/Q8.md`).
- **A′ is sharp exactly where A is, at least up to 28 points.** At every tight cell, the Q8-free classes are exactly
  the realisable ones (result 1).

A forbidden-configuration proof cannot use "all" obstructions, since their number grows fast (result 5). But for A it
seems to need only one: Q8. Next steps: look for a proof of A′, which is a hypergraph statement with no real numbers
in it, and test it further. That means the tight cell (30,27,13), on a machine with more memory, and Q8-free A-violators beyond 30 points.

## Files

- `tight.py`: scan of a cell, verdicts and shrinking.
- `census_min.py`: complete minimal-pattern census.
- `cert.py`, `verify_certs.py`, `minimal.py`: certificates, the independent checker, and the minimality and
  non-isomorphism check. Deleting any one edge of any of the 11 named patterns leaves a realisable configuration.
- `coverage.py`: cross-check. No REAL class contains any of the 11 patterns, and every bad class contains one.
- `certs/*.json`: certificates for the 11 patterns met in near-tight cells. Shared-middle cases are omitted, since the
  checker re-enumerates them.
- `results/`: logs, plus `near_tight_classes.log.gz` with every class and its verdict.

To reproduce: build `../cell25/ext`, then run
`CELLS=<dir> EXT=../cell25/ext python3 tight.py 14,12,6 21,18,9 23,21,10 10,7,4 12,10,5 17,13,7 19,16,8`
(slack-2 cells take `,5` for D = 5), then `python3 verify_certs.py certs/*.json`.
