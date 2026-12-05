# Erdős #64: a cubic graph with no cycle of length 4, 8, 16, 32, …?

Hard-slot attempt, started 2026-11-29. Erdős problem #64 (prize $1000): does every finite graph with minimum degree at
least 3 contain a cycle whose length is a power of 2? One counterexample would settle it. The best-studied place to look
is cubic graphs (every vertex has degree exactly 3). A cubic counterexample is a cubic graph with **no cycle of length 4, 8, 16, 32, …**. Triangles are allowed.

What was known before this search (from the problem page and its forum, as relayed to us; not re-checked here):
a cubic counterexample needs at least 30 vertices (Markström), a bipartite one at least 32, a cubic bipartite one at
least 64 (unrefereed forum search). General cubic graphs had been searched up to 34 vertices. (Update: Ducoffe–Dumitru, arXiv:2609.28594, Sep 2026, published an exhaustive search of all cubic graphs up to
48 vertices, and Markström's unpublished f(4) ≥ 54 already covers 52; see `ledger/erdos-64.md`.)

## Result so far

**Update 2026-12-05: no cubic counterexample with at most 60 vertices, so f(4) ≥ 62.** With the last c02 unit 0 parts
(PR 4603), `python3 explorer/erdos64/coverage.py 60` reports n = 60 COMPLETE: 2,954 finished units tile the whole search tree
exactly once, with no hits. Heavy shards were re-cut with `--sub2` and run with `--ckpt`. n = 62 and 64 are paused.

**Update 2026-12-03: no cubic counterexample with at most 58 vertices, so f(4) ≥ 60.** With the last n = 56 piece
(c00, PR 4220), `python3 explorer/erdos64/coverage.py 52 54 56 58` reports every size COMPLETE: the finished logs tile the
whole search tree exactly once, with no hits (271, 315, 435 and 1,176 units). Each chunk log passed the in-house audit, and so
did `coverage.py` (PR 4185, `review/REVIEW-2026-12-02.md`). n = 60 still has 48 missing units (shards 198, 201, 204, 221);
n = 62 and 64 are paused.

**There is no cubic counterexample with at most 52 vertices.** Stronger: every connected cubic graph with at most 52
vertices has a cycle of length 4, 8 or 16 (exhaustive computer search; all runs below forbid exactly 4, 8 and 16 during
generation). Sizes up to 50 passed the in-house audit (`ledger/audits.md`); 52 finished later the same day.

| Vertices | Cubic graphs with no 4-, 8- or 16-cycle | Search-tree nodes | CPU time | Log |
| --- | --- | --- | --- | --- |
| ≤ 30 | 0 | ≤ 10,262 | < 1 s each | selftest |
| 32 to 42 | 0 | 23,172 to 1,086,518 | 1 s to 1.7 min | `logs/n32-42.txt` |
| 44 | 0 | 2,434,012 | 4 min | `logs/n44-shards.txt` |
| 46 | 0 | 4,851,666 | 10 min | `logs/n46-shards.txt` |
| 48 | 0 | 10,026,304 | 28 min | `logs/n48-shards.txt` |
| 50 | 0 | 21,162,291 | 73 min | `logs/n50-shards.txt` |
| 52 | 0 | 45,049,700 | 3.7 h | `logs/n52-c00.json` to `n52-c20.json` (run with `hunt64.py`) |

For sharded runs the node count is summed over the shards, so it counts the top of the tree (about 770 nodes) once per
shard and is not directly comparable with an unsharded total. Larger sizes are helper chunks (see below). Odd vertex
counts are impossible for cubic graphs.

Side result (a cross-check, not new): the smallest cubic graphs with no 4-cycle and no 8-cycle have 24 vertices; there
are exactly 4 of them, then 23 on 26 vertices, 251 on 28, and 2,839 on 30. Every one of them has a 16-cycle.

## How the search works (`cubgen.c`)

An orderly generator in the style of Brinkmann's cubic-graph generator:

- Graphs are built in breadth-first order from vertex 0. When vertex `v` is processed, its missing neighbours are
  either already-numbered vertices `w > v` or brand-new vertices.
- A graph is output only for its breadth-first numbering with the lexicographically smallest list of neighbour rows.
  After vertex `v` is processed its row is final, so every other breadth-first numbering is followed as far as it only
  uses vertices whose 3 neighbours are already known; if any gives a smaller prefix, the whole branch is cut.
- Adding edges never destroys a cycle, so a partial graph that already contains a 4-, 8- or 16-cycle is cut at once.
  This is what makes the search fast: the work grows about 2.6 times per 2 extra vertices.
- Each accepted graph is then checked for every power of 2 up to its size; a graph passing that is printed as `HIT`.

Splitting for helpers: the search tree is cut at vertex 14 into 256 shards (each is exactly one partial graph, and the
numbering of these shards is the same for every size from 32 vertices up). A heavy shard can be cut further at vertex
22 (`-S 22:M:k`). The work is very uneven: at 44 vertices, shard 226 alone is a quarter of the time.

## Checks done

Rows marked (selftest) are rerun by `hunt64.py selftest`; the others were one-off runs on 2026-11-29.

| Check | Result |
| --- | --- |
| All connected cubic graphs, 4 to 20 vertices (OEIS A002851) | exact match, up to 510,489 (selftest: to 18) |
| Triangle-free cubic, 6 to 22 vertices (A014371) | exact match, up to 1,435,720 (selftest: to 18) |
| Girth ≥ 5 cubic, 10 to 22 vertices (A014372) | exact match, up to 90,938 (selftest: to 20) |
| No 4-cycle (triangles allowed), 16 to 22 vertices, against nauty `geng -c -d3 -D3 -f` | 269, 2,761, 36,101, 553,227: exact match (selftest: 16, 18) |
| All 553,227 square-free cubic graphs on 22 vertices, checked by the independent `check_cycles.py` | every one has an 8-cycle, matching `cubgen -f 4,8` (0 graphs) |
| The 4 / 23 / 251 / 2,839 graphs without 4- and 8-cycles (24 to 30 vertices), checked by `check_cycles.py` | none has a 4- or 8-cycle, all have a 16-cycle, matching `cubgen` (0 graphs avoiding all three) |
| Pairwise non-isomorphic output (nauty `labelg`) | 251 and 2,839 distinct canonical forms |
| Shards partition the search (sum over the 256 shards, and over sub-splits) | exact match (selftest) |
| In-house audit (separate session): code review, own C cycle checker against geng for 18 forbidden sets, shard reruns | pass with notes, see `ledger/audits.md` |

`check_cycles.py` was written separately (Python, depth-first search with a distance bound) so that it shares no code
with `cubgen.c`.

## Running a chunk (helpers)

Needs Python 3 and a C compiler (`gcc` or `clang`); nothing else.

```
python3 explorer/erdos64/hunt64.py selftest          # under a minute; must print SELFTEST PASS
python3 explorer/erdos64/hunt64.py run --n 54 --res 226 --sub 22:32:0:8 --log explorer/erdos64/logs/n54-c05.json
```

The issue gives the exact command. The run is resumable: if your machine restarts, run the same command again and
the finished shards are skipped. If it prints `HIT`, stop and post the line in the issue.

## Open questions turned into tasks or ideas

- Cubic graphs on 54 vertices: 17 helper chunks, about 9 CPU hours (see `QUEUE.md`); 56 (about 24 CPU hours) is the
  next batch. `plan.py N` cuts any size from the measured n = 50 shard times.
- Speed-up idea: a canonical graph whose code starts with a pure tree for 14 rows has girth ≥ 9, so it needs ≥ 58
  vertices (the (3,9)-cage); shard 0 could be skipped below 58. Not used yet.
- Non-cubic graphs: a smallest counterexample has minimum degree 3 and (after deleting edges between two vertices of
  degree ≥ 4) every edge has an end of degree 3, but it need not be cubic. `cubgen` only covers cubic graphs. A
  generator for degrees 3 and 4 is an open tooling task.
- Structured families beyond exhaustive reach (Cayley graphs, voltage lifts of small base graphs): not started.

## Structured families: vertex-transitive, symmetric and Cayley graphs (`vt/`)

Exhaustive search cannot reach the sizes where long power-of-2 cycles (32, 64, …) start to matter, so we also
checked every graph in three published censuses of highly symmetric cubic graphs. In a vertex-transitive graph every
vertex looks the same, so it is enough to look for cycles through vertex 0. `vt/vtcyc.c` does exactly that: for
L = 4, 8, 16, 32, … up to the number of vertices it runs a depth-first search for an L-cycle through vertex 0 (with a
distance bound), and stops at the first length it finds. A graph where no length is found would be a counterexample.

| Census | Graphs | Result | First power of 2 found (4 / 8 / 16 / 32) | Log |
| --- | --- | --- | --- | --- |
| Cubic Cayley graphs, orders 4 to 5,000 (Potočnik, graphsym.net, `CubicCayUpTo5000.zip`) | 1,939,864 | **every one has a 4-, 8-, 16- or 32-cycle** | 39,585 / 185,799 / 1,694,924 / 19,556 | `logs/cayley/cayley-5000-by-order.txt` |
| Cubic vertex-transitive graphs, up to 1,280 vertices (Potočnik–Spiga–Verret) | 111,360 | every one has a 4-, 8-, 16- or 32-cycle | 5,756 / 16,624 / 88,880 / 100 | `logs/cayley/vt-census-1280-by-order.txt`, `vt-census-need-C32.txt` |
| Cubic symmetric graphs, up to 2,048 vertices (Conder) | 796 | every one has a 4-, 8-, 16- or 32-cycle | 3 / 55 / 715 / 23 | `logs/cayley/conder-symmetric-2048.txt` |

The graph totals match the census authors' counts exactly (1,939,864 and 111,360). No graph needed a 64-cycle check,
and the search never ran out of budget (no `?` results). The smallest Cayley graph and the smallest vertex-transitive
graph with no 4-, 8- or 16-cycle both have 180 vertices. The vertex-transitive and symmetric sweeps repeat
checks others have already published (hipotures/conjectures on Zenodo; mcolsen/erdos-gyarfas on GitHub; Conder's
census up to 10,000 by both), and our numbers agree with theirs (100 vertex-transitive graphs need a 32-cycle;
the smallest has 180 vertices). **As far as we know, nobody had published a sweep of the Cayley census up to 5,000.**
On the theory side, Burkhart (arXiv:2611.05060, Nov 2026) proved the conjecture for every odd-order Cayley graph and
every Cayley graph of a nilpotent group.

Reproduce: `cc -O2 -o vt/vtcyc vt/vtcyc.c`, download the census, then
`sh vt/cay_sweep.sh CubicCayUpTo5000.zip 0 1 out/` (about 15 minutes on 3 cores for all 1.94 million graphs;
the zip is 15.7 GB). For the other two censuses, `vt/census2lines.py` and `vt/conder2lines.py` convert the files to
`vtcyc` input. The sparse6 reader in `vtcyc -s6` was checked against networkx-written sparse6 for all 796 Conder
graphs: identical output to the plain adjacency-list input.

## Near misses: the smallest cubic graph with no 4-, 8- or 16-cycle (`gadgets/`, `anneal/`, `lifts/`)

Write f(4) for the smallest number of vertices of a cubic graph with no cycle of length 4, 8 or 16. Exoo
(arXiv:1403.5636) showed f(4) ≤ 78 and quoted 54 ≤ f(4) from an unpublished computation of Markström; Garcia
(arXiv:2609.04686) repaired details of Exoo's constructions. The exhaustive runs show directly that f(4) > 60, so f(4) ≥ 62
(every cubic graph on at most 60 vertices has a 4-, 8- or 16-cycle; sizes 54 to 60 checked by `coverage.py`).

Tools for the upper side (no record beaten yet):

- `gadgets/`: Exoo-style **gadget substitution**. Every vertex of a small cubic base graph is replaced by a
  3-terminal gadget (a cubic graph minus one vertex). The cycle lengths of the result are exactly the cycle lengths
  inside the gadgets, together with, for every cycle C of the base, |C| plus one path length per gadget on C (a cycle
  visits a gadget at most once, since each visit uses 2 of its 3 terminals). `gadlib.c` builds the gadget library from
  `cubgen -f none -o` output, `mklib.py` keeps gadgets whose own cycles avoid the forbidden lengths, `gsearch.c`
  searches bases × gadgets × terminal orders, and `expand.py` writes the actual graph for an independent check with
  `check_cycles.py`. It re-finds a 78-vertex graph (9 copies of Exoo's 7-vertex gadget and one 15-vertex gadget on a
  10-vertex base); `check_cycles.py` confirms no 4-, 8- or 16-cycle. Among all gadgets with at most 17 vertices, only
  5 kinds avoid 4-, 8- and 16-cycles inside (sizes 1, 3, 7, 7 and 15).
- `anneal/anneal64.c`: simulated annealing over cubic graphs with degree-preserving edge swaps, counting forbidden
  cycles incrementally. It finds the 24-vertex graphs with no 4- or 8-cycle easily, but for {4, 8, 16} on 72 to 78
  vertices it gets stuck at one forbidden cycle. `-i FILE -s 1` starts from a given graph after removing two adjacent
  vertices.
- `lifts/lift64.c`: random cyclic covers of small base multigraphs. On up to 200 vertices it found no graph without
  4-, 8- and 16-cycles in about 2 million tries.

`check_cycles.py` now also reads the long graph6 header used for graphs with 63 or more vertices.

### Gadget search on larger bases (helper chunks)

`gsearch` now orders the base vertices by maximum-cardinality search, so base cycles close as early as possible; this
made 14-vertex bases about 100 times faster. Results with the 5-gadget library `gadgets/lib4816.txt` and at most
76 vertices (anything found would beat the record of 78):

| Base graphs (connected cubic) | Count | Result | Log |
| --- | --- | --- | --- |
| 10 vertices | 19 | none ≤ 76 (and a 78 is re-found) | selftest |
| 12 vertices | 85 | none ≤ 76 (agrees with Garcia, Prop. 6.1) | one-off run |
| 14 vertices | 509 | none ≤ 76 | `logs/gadgets/b14-all-nmax76.txt` |
| 16 vertices | 4,060 | running (maintainers) | |
| 18 vertices | 41,301 | bases 0-59 maintainers; 60 onwards in helper chunks | `logs/gadgets/b18-*.json` |

This is evidence about one design space (these gadgets on these bases), not a lower bound on f(4).
Helpers: `python3 explorer/erdos64/gadgets/gadhunt.py selftest` (about 15 s), then the command in the issue, e.g.
`python3 explorer/erdos64/gadgets/gadhunt.py run --base 18 --range 60:200 --log explorer/erdos64/logs/gadgets/b18-g00.json`.
It is resumable (blocks of 10 bases). The work per base varies a lot: early bases (many short cycles) take minutes,
late ones a fraction of a second. A `HIT` line is a cubic graph with no 4-, 8- or 16-cycle on at most 76 vertices.
