# Erdős #64: a cubic graph with no cycle of length 4, 8, 16, 32, …?

Hard-slot attempt, started 2026-11-29. Erdős problem #64 (prize $1000): does every finite graph with minimum degree at
least 3 contain a cycle whose length is a power of 2? One counterexample would settle it. The best-studied place to look
is cubic graphs (every vertex has degree exactly 3). A cubic counterexample is a cubic graph with **no cycle of length 4, 8, 16, 32, …**. Triangles are allowed.

What was known before this search (from the problem page and its forum, as relayed to us; not re-checked here):
a cubic counterexample needs at least 30 vertices (Markström), a bipartite one at least 32, a cubic bipartite one at
least 64 (unrefereed forum search). General cubic graphs had been searched up to 34 vertices.

## Result so far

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
