# Maximum assortativity of a fixed degree sequence

Question (J. F. Alm, from Alm and Mack, arXiv:1606.08768): for a fixed degree sequence, how large can the
assortativity r (Newman's degree correlation) be over all simple graphs with those degrees, and how does that
maximum depend on the degree distribution, especially for power laws? In the paper, greedy rewiring of
`networkx.barabasi_albert_graph(1000, 3)` networks sometimes stalled below r = 0.3.

Ledger: [`ledger/max-assortativity.md`](../../ledger/max-assortativity.md).

## Files

| File | What it does |
| --- | --- |
| `maxr.py` | Exact maximum r for any degree sequence; the closed-form rank bound; `python3 maxr.py selftest` (brute force on small sequences) |
| `alm_setup.py` | Alm and Mack's setup: BA(1000, 3), Xulvi-Brunet–Sokolov greedy rewiring towards positive r, vs the exact maximum |
| `sweep.py` | Exact maximum for BA(n, m) over a range of seeds |
| `plaw.py` | Pilot: power-law sequences, exact maximum vs rank bound |
| `gaptest.py` | Stress test of the rank bound on mixed random sequences (ER, BA, power law, two-value) |
| `ba_scaling.py` | Rank bound for BA(n, 3), n = 10^3 to 10^5 |
| `run_chunk.py` | Helper chunks (`plaw` exponent grid, `allseq` all small sequences); `python3 run_chunk.py selftest` |
| `logs/` | Unedited outputs |

Requirements: Python 3.10+, `numpy`, `scipy` (1.9+, for HiGHS `milp`), `networkx`.

## How the exact maximum is computed (MA-1)

With the degrees fixed, the only part of r that depends on the wiring is S = sum over edges of d_u d_v
(Winterbach et al. 2012 used this to compute the maximum by b-matching). We group vertices by degree. A graph is
then described, as far as S is concerned, by its joint degree matrix e[k][l] (number of edges between degree-k and
degree-l vertices), and by Stanton–Pinar / Amanatidis–Green–Mihail an integer matrix is realisable by a simple
graph exactly when the rows add up (k n_k), e[k][l] <= n_k n_l and e[k][k] <= C(n_k, 2). So the maximum is a small
integer program (one variable per pair of distinct degree values: about 800 for BA(1000, 3)), solved to optimality
with HiGHS. We do not rely on the realisability theorem: `build_graph` constructs an explicit simple graph from
the optimal matrix (stubs dealt round robin, then Havel–Hakimi in each block), checks every degree and that there
are no loops or repeated edges, and recomputes r from the edge list. The LP relaxation is reported as an
independent upper bound; on every BA(1000, 3) sequence below it agrees with the built graph to within 1e-5.

## The rank bound (MA-3), with proof

Write the degrees in decreasing order d_0 >= d_1 >= ... >= d_{n-1} (ties broken arbitrarily), 2m = sum d_i and
V = sum d_i^3 - (sum d_i^2)^2 / (2m). A short calculation from Newman's formula gives, for every graph G with these
degrees,

    1 - r(G) = (sum over edges uv of (d_u - d_v)^2) / V.

**Claim.** For every simple graph with these degrees,

    sum over edges (d_u - d_v)^2  >=  D_top := sum over h of  sum_{j=1}^{t_h} (d_h - d_{h+j})^2,
    t_h = min(d_h - h, n - 1 - h) when positive, else 0,

so r_max <= 1 - D_top / V.

*Proof.* Charge each edge to its endpoint of smaller index (the "higher" vertex). The vertex of index h has only h
vertices above it, so at least d_h - h of its d_h edges (when positive) go to distinct vertices below it, and
all of those edges are charged to it. Their costs (d_h - d_u)^2 are smallest when the u are the next t_h vertices
below h, because the degrees decrease down the list. Each edge is charged exactly once, so summing over h gives a
lower bound on the total. QED.

The same argument from the bottom (charge to the lower endpoint; a vertex with g vertices below it has at most g
lower neighbours) gives a second valid bound; `rank_bound` takes the better of the two. For power laws only the top
one ever matters.

In words: **a vertex whose degree is bigger than its rank cannot find enough partners at least as big as itself**,
so part of its links must go "down" to much smaller vertices, and each such link costs the square of the degree
gap. Only the few vertices with d_h > h pay (the vertices above the h-index of the degree sequence: 20 to 25 of
them in a BA(1000, 3) network), and the biggest hub alone typically pays about 40% of the total.

## Results so far

All numbers are reproducible from the commands in the log names.

1. **Alm's setup has a genuine ceiling below 0.3 (MA-2).** For `barabasi_albert_graph(1000, 3, seed=s)`,
   s = 0..199, the exact maximum r ranges from 0.163 to 0.663 (median 0.385); **40 of the 200 sequences (20%)
   cannot reach r = 0.3 by any wiring**. Log: `logs/ba1000-m3-seeds0-199-exact.jsonl` (`python3 sweep.py 1000 3 0 200`).
2. **Greedy was not the problem.** On seeds 0..9, 200,000 steps of the Xulvi-Brunet–Sokolov greedy rewiring end
   within 0.003 to 0.008 of the exact maximum (for example seed 0: greedy 0.2855, exact max 0.2899; seed 8:
   0.2362 vs 0.2401). Log: `logs/ba1000-m3-seeds0-9-greedy-vs-exact.jsonl` (`python3 alm_setup.py 1000 3 0 10`).
3. **The rank bound is almost exact for heavy-tailed sequences.** BA(1000, 3), 200 seeds: bound minus exact
   maximum is between 9.5e-6 and 3.1e-4 (`logs/ba1000-m3-seeds0-199-rank-bound.jsonl`). Power-law sequences with
   exponent 2.2, 2.5, 3.0, 3.5 and n = 1000, 10000 (32 sequences): gap at most 5.4e-4
   (`logs/plaw-pilot-rank-bound-gap.txt`). It is **not** tight for dense, non-heavy-tailed graphs (dense
   Erdős–Rényi: gaps up to 0.19), see `logs/gaptest-seed2-150.txt`.
4. **For heavier tails the maximum is negative.** Every one of the 8 sampled power-law sequences with exponent 2.2
   (n = 1000 and 10000) has r_max between -0.36 and -0.12: no wiring at all makes them assortative. This matches the
   2026 theorem of Kaufmann, Schaller, Bläsius and Lengler (negative r for every graph when the exponent is below 7/3).
   Exponent 2.5 already gives negative maxima in 6 of 8 samples.
5. **BA ceilings keep falling with size.** Rank bound for BA(n, 3), 20 seeds per n: median 0.37 (n = 1000), 0.33
   (10^4), 0.27 (10^5); the share of sequences whose bound is below 0.3 grows from 30% to 70%. The bound is an upper
   limit; it was compared with the exact maximum only up to n = 3·10^4 (2 seeds per n), so at n = 10^5 these are
   ceilings, not exact values. (30% at n = 1000 here versus 20% in item 1 is sample size: 20 seeds versus 200.)
   Log: `logs/ba-scaling-n1e3-1e5.jsonl` (`python3 ba_scaling.py 20`).

## Open questions (good next steps)

- Prove that the rank bound is asymptotically tight for power-law sequences (gap / (1 - r_max) -> 0), ideally by a
  construction: hubs joined to everything above them, overflow sent to the vertices just below.
- Turn D_top / V into an explicit formula in the exponent and n (integral approximation of the sorted degrees).
- Characterise the sequences where the bound is exact (about half of all 8-vertex sequences, see the `allseq` chunks).
