# Erdős #64: what is known about a smallest counterexample, and what it buys the search

Structure thread, started 2026-11-30. Goal: use reducibility and structure lemmas about a *minimal* counterexample
to shrink the exhaustive search, or to prove the conjecture for a restricted class. This page records the literature
check, the lemmas (with short proofs, so the Auditor can check them without the papers), one small new lemma, and
two measured conclusions:

1. **For the cubic search (`cubgen.c`, `hunt64.py`), minimality gives essentially no extra pruning.** The search
   already cuts every partial graph that contains a 4-, 8- or 16-cycle, and that is exactly what "forbidden
   configuration" means for this problem (see section 3).
2. **For graphs that are not cubic, the lemmas do prune, but not enough.** A mixed-degree version of `cubgen`
   (`mixed/mixgen.c`) that builds in every lemma below grows about 2.2 times per extra vertex, no faster than the
   published SAT search that reached 40 vertices. The cost is driven by the number of vertices of degree 4 or more;
   at 22 vertices, allowing at most one such vertex makes the search about 450 times cheaper than allowing all of
   them. So the lever that would matter is a **theorem bounding the number of high-degree vertices**, which is
   an open question posed by Ducoffe and Dumitru (section 5).

Notation: a *counterexample* is a finite simple graph with minimum degree at least 3 and no cycle of length
4, 8, 16, 32, …. A *minimal counterexample* has the fewest vertices, and among those the fewest edges. `n` is
its number of vertices, `m` its number of edges, `L` the set of vertices of degree exactly 3 and `H` the set of
vertices of degree at least 4 (`ℓ = |L|`, `h = |H|`).

## 1. Literature (checked 2026-11-30)

| Result | Source | Status here |
| --- | --- | --- |
| True when the average degree is large enough | Liu–Montgomery 2020 | not checked |
| `H` is independent; every vertex has a degree-3 neighbour; `ℓ ≥ 4n/7` | Carr, arXiv 2605.22844 (May 2026), building on Markström 2004 | proofs re-checked below (M0, M1) |
| `m ≤ 2n − 2`; `ℓ ≥ 2n/3 + 1`; every degree-3 vertex has a degree-3 neighbour; every edge lies on a cycle of length `2^k + 1`; 2-edge-connected; if not 2-connected then one cut vertex splitting `G` into two equal halves; no `2^j`-subdivision of a graph of minimum degree 3. Exhaustive SAT search: no counterexample on ≤ 40 vertices (any graph), ≤ 48 (cubic), ≤ 66 (bipartite) | Ducoffe–Dumitru, arXiv 2609.28594 (Sep 2026) | lemmas M0–M4 re-proved below; search not re-run |
| Every graph of minimum degree 3 on ≤ 23 vertices has a 4- or 8-cycle (DRAT-certified) | Garcia, arXiv 2609.04686 | not checked |
| Cubic counterexamples on ≤ 40 vertices are 3-connected (computational) | Allikvere, Zenodo 10.5281/zenodo.21650783 | not checked |
| Cubic bipartite: none on ≤ 58 (Tranquilli, arXiv 2608.02675), ≤ 62 (forum, sallerk), ≤ 70 (Zhang, Zenodo 10.5281/zenodo.22728410, unrefereed) | as listed | not checked |
| True for 3-connected cubic planar graphs (a cycle of length 4 to 128) | Heckman–Krakovski 2013 | not checked |
| True for 3-connected cubic projective-planar graphs of edge-width ≥ 48 | Culus, arXiv 2610.26403 (Oct 2026) | not checked |
| True for `P_13`-free graphs | Hegde–Sandeep–Shashank, arXiv 2410.22842 | not checked |
| True for Cayley graphs of odd order and of nilpotent groups | Burkhart, arXiv 2611.05060 (Nov 2026) | not checked |
| `f(5) ≤ 370` (cubic, no 4-, 8-, 16-, 32-cycle) | Henry, Zenodo 10.5281/zenodo.23886386 (Nov 2026, unrefereed) | not checked |

Open questions stated by Ducoffe–Dumitru (section 6 of their paper): is a minimal counterexample always
2-connected (and a minimal cubic one)? Is `m ≤ 3n/2 + o(n)`? Is `h ≤ n/k` for some constant `k > 3`?

The area is busy (at least eight preprints in 2026, several AI-assisted). Plain reducibility lemmas of the
"delete or contract something small" kind are taken; the ones below are the ones the searches can use.

## 2. The lemmas (short proofs)

Let `G` be a minimal counterexample. Every graph with fewer vertices and minimum degree ≥ 3 has a power-of-2 cycle,
and so does every graph on `n` vertices with fewer edges and minimum degree ≥ 3.

**M0. No proper subgraph of `G` has minimum degree ≥ 3.** A subgraph has no power-of-2 cycle either, and it has
fewer vertices or fewer edges.

**M1. `H` is independent.** Deleting an edge between two vertices of degree ≥ 4 keeps minimum degree ≥ 3 (M0).

**M2. Every vertex of `L` has a neighbour in `L`.** If all three neighbours of `x ∈ L` were in `H`, deleting `x`
leaves them with degree ≥ 3 (M0).

**M3. `m ≤ 2n − 2`.** Take `x ∈ L` (exists by M1). By M0, `G − x` and all its subgraphs have a vertex of degree
≤ 2, so `G − x` can be taken apart one vertex at a time, each having ≤ 2 remaining neighbours when removed; the last
two vertices share at most one edge. So `m − 3 ≤ 2(n − 1) − 3`.

**M4. `ℓ ≥ 2n/3 + 1`, so `h ≤ n/3 − 1`.** (Ducoffe–Dumitru, Thm 3.7; we use it in the search only as a pruning
cap and re-checked their proof: each vertex of `H` has ≥ 4 neighbours, all in `L` by M1; each vertex of `L` has
≤ 2 neighbours in `H` by M2; the degree-3 vertices with two `H`-neighbours form the edges of a simple graph on `H`
with no power-of-2 cycle and no subgraph of minimum degree 3, hence with ≤ 2h − 3 edges when h ≥ 2. So ℓ ≥ 4h − (2h − 3) = 2h + 3; the cases h ≤ 1 are direct.)

**M5 (new, small). The peeling lemma.** Let `S` be any non-empty proper subset of the vertices. Delete `S`, then
repeatedly delete every vertex whose degree has dropped below 3. By M0 this always ends with the empty graph.
In particular, for every component `C` of the graph `G[L]` (the degree-3 vertices and the edges between them),
if `H` is non-empty there is a vertex `v ∈ H` with at least `d(v) − 2` neighbours in `C`.

*Proof.* What survives the peeling has minimum degree ≥ 3, so by M0 it is empty. For the second part, deleting
`C` lowers no degree in `L \ C` (an edge from `C` to `L \ C` would put both ends in one component). If every
`v ∈ H` kept ≥ 3 neighbours, the peeling would stop at once and leave `H ∪ (L \ C)` (non-empty), a contradiction.

*Corollary.* If a component of `G[L]` is a single edge `xy`, then `x`, `y` and some vertex `v` of degree exactly 4
form a triangle. (`v` needs `d(v) − 2 ≥ 2` neighbours in `{x, y}`, so both, and `d(v) − 2 ≤ 2`.)

**M6 (new, small). Counting identity.** Write `r` for the number of components of `G[L]` and `κ` for its cycle
rank (edges minus vertices plus components). Then the number of edges between `L` and `H` is
`ℓ + 2r − 2κ`, and therefore `ℓ ≥ 2h + κ`.

*Proof.* Each vertex of `L` has degree 3, so the `L`–`H` edges number `3ℓ − 2·e(G[L]) = 3ℓ − 2(ℓ − r + κ)`.
This is at least `4h` (M1 and degrees ≥ 4), and `r ≤ ℓ/2` because every component has ≥ 2 vertices (M2). ∎

So `G[L]` having many cycles forces many degree-3 vertices. Together with M4 this gives `ℓ ≥ 2h + max(3, κ)`.

## 3. Why minimality does not speed up the cubic search

A "forbidden configuration" lemma says: a counterexample cannot contain the subgraph `K`. If `K` contains a
power-of-2 cycle, `cubgen` already cuts any partial graph containing `K` (for 4, 8 and 16 at the moment the cycle
closes; longer ones at the end). If `K` has no power-of-2 cycle, then `K` can only be excluded from *minimal*
counterexamples, by replacing it with something smaller. For cubic graphs, the natural replacements all change
some cycle lengths by a fixed amount (contracting a triangle adds 1 or 2, removing a
bridge side changes nothing usable, cutting along 2- or 3-edge cuts adds lengths of the two sides), and adding a
fixed amount does not preserve "is a power of 2". The minimality facts that *are* known for cubic graphs
(connected, 2-edge-connected unless two equal halves, 3-connected below 41 vertices per Allikvere) are global:
they can only be tested on a finished graph, while `cubgen` spends its time on partial graphs. M1–M4 hold
automatically for cubic graphs. So there is nothing to add to `hunt64.py`; its pruning is already the right kind.

The only exact replacement we know of is length-preserving: a 3-terminal piece `X` cut off by 3 edges can be swapped
for a smaller piece `X'` (no power-of-2 cycle inside) if every terminal-to-terminal path length of `X'` is also one
of `X`. Among cubic gadgets up to 17 vertices only five avoid 4-, 8- and 16-cycles inside (sizes 1, 3, 7, 7, 15,
see `gadgets/`), and Garcia's window calculus shows Exoo's 15-vertex gadget cannot be traded for a 7-vertex one in
the 78-vertex record, so this gives nothing at the sizes the search reaches.

## 4. The mixed-degree search (dead end, kept for the record)

`mixed/mixgen.c` is `cubgen` extended to minimum degree 3 with maximum degree `D ≥ 4`, with M1–M5 built in as
pruning rules (M5 is applied whenever a peeling run from a finished vertex only touches finished vertices). It is
validated in `mixed/README.md`: with all pruning off it reproduces the counts of all connected graphs of minimum
degree ≥ 3 on 5 to 8 vertices (OEIS A007111 minus the cubic ones), and each pruning rule removes exactly the graphs
that an independent Python filter says it should (7 to 9 vertices).

Measured on one core (forbidding 4, 8, 16; structure on; no graph found, as expected at these sizes):

| Vertices | 16 | 17 | 18 | 19 | 20 | 21 | 22 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Max degree 4 only, seconds | 0.1 | 0.25 | 0.8 | 2.0 | 4.6 | 12.6 | 25.7 |
| All max degrees, seconds | 7.6 | | 315 | | | | |

| At 22 vertices, max degree 4: vertices of degree 4 allowed | ≤ 1 | ≤ 2 | ≤ 3 | ≤ 4 | ≤ 5 | ≤ 6 (all, by M4) |
| --- | --- | --- | --- | --- | --- | --- |
| Seconds | 0.06 | 0.65 | 3.2 | 9.7 | 18.7 | 25.7 |

Growth is about 2.2 times per vertex even with maximum degree 4, and larger maximum degrees are far more
expensive. Ducoffe–Dumitru's SAT search took 50 s at 22 vertices and 2.2·10^5 s at 40; we are not faster, so pushing
the all-graphs bound past 40 this way is not where this lab has an edge. (By contrast `cubgen` beats their cubic
SAT search by roughly 200 times at 48 vertices.) M5 cut about 10% of the nodes.

## 5. What would change the picture

The table shows the whole cost sits in vertices of degree ≥ 4. Any theorem of the form "a minimal counterexample
on at most N vertices has at most 1 (or 2) vertices of degree ≥ 4" would make the all-graphs search almost as cheap
as the cubic one, and our cubic results (no cubic counterexample on ≤ 52 vertices so far) would then carry over to
all graphs. The best known bound is `h ≤ n/3 − 1` (M4). By M6 and the proof of M4, improving it comes down to showing
that the degree-3 vertices with two high-degree neighbours, viewed as edges of a graph on `H`, number noticeably
fewer than `2h`. We did not find a proof; this is the open question to hand to anyone who wants to try.
