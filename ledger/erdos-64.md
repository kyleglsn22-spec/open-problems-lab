---
problem: Erdős #64 (Erdős–Gyárfás), $1000
source: https://www.erdosproblems.com/64
lean_statement: none yet
status: active
---

# Erdős #64: a cycle whose length is a power of 2

## Statement
Does every finite graph with minimum degree at least 3 contain a cycle of length 2^k for some k ≥ 2 (that is, a cycle
of length 4, 8, 16, 32, …)? A single counterexample answers it.

## Known results
| Bound or result | Reference | Checked by us? |
| --- | --- | --- |
| True when the minimum degree is large enough | Liu–Montgomery (2020) | no |
| A cubic counterexample has at least 30 vertices | Markström (2004) | yes, implied by C64-1 |
| A bipartite counterexample has at least 32 vertices | Nowbandegani–Esfandiari (2011) | no |
| A cubic bipartite counterexample has at least 60 vertices; at least 64 by an unrefereed search | Tranquilli, arXiv 2608.02675; forum (sallerk, Aug 2026) | no |
| General cubic graphs searched up to 34 vertices | forum (sallerk, Aug 2026) | yes, implied by C64-1 |
| No counterexample on ≤ 40 vertices (any graph with min degree 3); cubic ≤ 48; bipartite ≤ 66 | Ducoffe–Dumitru, arXiv 2609.28594 (Sep 2026), SAT modulo symmetries | cubic part: yes, implied by C64-1/C64-2 |
| Cubic vertex-transitive graphs ≤ 1,280 and Conder's symmetric census ≤ 10,000 all have a cycle of length 4, 8, 16 or 32 | hipotures/conjectures (Zenodo 10.5281/zenodo.24624865); mcolsen/erdos-gyarfas (GitHub) | yes for VT ≤ 1,280 and symmetric ≤ 2,048 (C64-3 notes) |
| Cayley graphs of odd order, and of nilpotent groups | Burkhart, arXiv 2611.05060 (Nov 2026) | no |
| Structure of a minimal counterexample: vertices of degree ≥ 4 are independent, every vertex has a degree-3 neighbour, at least 4n/7 vertices have degree 3 | Carr, arXiv 2605.22844 (May 2026), building on Markström 2004 | re-proved in `STRUCTURE.md` (M0, M1) |
| Every graph with minimum degree 3 on ≤ 23 vertices has a 4- or 8-cycle (DRAT-certified) | Garcia, arXiv 2609.04686 | no |
| Cubic counterexamples on ≤ 40 vertices are 3-connected (computational) | Allikvere, Zenodo 10.5281/zenodo.21650783 | no |
| True for 3-connected cubic projective-planar graphs of edge-width ≥ 48 | Culus, arXiv 2610.26403 (Oct 2026) | no |
| f(5) ≤ 370 (cubic, no 4-, 8-, 16-, 32-cycle) | Henry, Zenodo 10.5281/zenodo.23886386 (Nov 2026, unrefereed) | no |
| A cubic bipartite counterexample has more than 70 vertices (i.e. at least 72) | Zhang, Zenodo 10.5281/zenodo.22728410 (unrefereed) | no |
| f(4) (smallest cubic graph with no 4-, 8-, 16-cycle): 54 ≤ f(4) ≤ 78 (lower bound unpublished, Markström) | Exoo arXiv 1403.5636; Garcia arXiv 2609.04686 | upper: yes (78-vertex graph rebuilt, `gadgets/`); lower: f(4) ≥ 62 by C64-5 (unpublished 54 beaten) |

## Claims
| ID | Claim | Author (person + AI/model) | Status | Evidence |
| --- | --- | --- | --- | --- |
| C64-1 | No cubic counterexample with at most 50 vertices: every connected cubic graph on at most 50 vertices has a cycle of length 4, 8 or 16 | Kyle + Claude Opus 5.5 | audited (exhaustive computer search, pass with notes) | `explorer/erdos64/` (cubgen.c, logs n32-42 to n50) |
| C64-2 | The same for 52 vertices | Kyle + Claude Opus 5.5 | audited (computer search, same audited code; `coverage.py` reports n = 52 complete; 8 random units from 8 logs rerun identical, audit of PR 4300) | `explorer/erdos64/logs/n52-c*.json` |
| C64-4 | No cubic counterexample with at most 58 vertices (sizes 54, 56, 58 exhaustive via helper chunks), so f(4) ≥ 60 | Kyle + Claude Opus 5.5 + helper seats (incl. Ben Bailey (RocketSloth)) | audited (each chunk log; whole-size coverage by `coverage.py`, PR 4185; last piece PR 4220) | `explorer/erdos64/logs/n54-*.json`, `n56-*.json`, `n58-*.json`, `coverage.py` |
| C64-5 | No cubic counterexample with at most 60 vertices (n = 60 exhaustive via 2,954 helper units), so f(4) ≥ 62 | Kyle + Claude Opus 5.5 + helper seats (incl. Ben Bailey (RocketSloth)) | audited (each chunk log; `coverage.py` reports n = 60 COMPLETE; last units PR 4603) | `explorer/erdos64/logs/n60-*.json`, `coverage.py` |
| C64-3 | Every cubic Cayley graph with at most 5,000 vertices (all 1,939,864 in Potočnik's census) has a cycle of length 4, 8, 16 or 32 | Kyle + Claude Opus 5.5 | audited (computer search; independent recomputation agreed on orders 4-178, 180, 240, 324, 336, 360, 720, 2400, 5000; covers Potočnik's census, complete per its authors) | `explorer/erdos64/vt/`, `logs/cayley/cayley-5000-by-order.txt` |

Side fact found on the way (agrees with the literature as far as we know): the smallest cubic graphs with no 4- and no
8-cycle have 24 vertices (4 graphs; then 23 on 26, 251 on 28, 2,839 on 30), and every one of them has a 16-cycle.

## Log
- 2026-12-05: last n = 60 units (c02 unit 0 parts, Ben Bailey (RocketSloth)'s helper seat, PR 4603) merged. `coverage.py 60` reports COMPLETE: 2,954 units, 0 missing, 0 clashes, no hits. So no cubic counterexample on ≤ 60 vertices (C64-5), f(4) ≥ 62. n = 62 and 64 stay paused (partial logs on main); no n = 66.
- 2026-12-03: n = 56 c00 (PR 4220) completed n = 56. `coverage.py` (PR 4185) reports 52, 54, 56 and 58 COMPLETE with no hits, so no cubic counterexample on ≤ 58 vertices (C64-4). n = 60 has 48 missing units; 62 and 64 paused.
- 2026-11-29: orderly generator `cubgen.c` (C4/C8/C16 pruning during generation), validated against OEIS counts,
  nauty `geng` and an independent Python checker. Exhaustive runs: no cubic counterexample on ≤ 52 vertices. Audit of ≤ 50: pass
  with notes (logs for 32 to 46 rerun with exactly 4, 8, 16 forbidden, as the audit asked). 54 cut into helper chunks
  (see `QUEUE.md`).
- 2026-11-29 (second thread): swept the cubic Cayley census up to 5,000 vertices (C64-3), re-ran the vertex-transitive
  census to 1,280 and Conder's symmetric census to 2,048 (all agree with published sweeps), built a gadget-substitution
  search (`gadgets/`) that re-finds Exoo's 78-vertex graph.

## Dead ends
- Simulated annealing (`anneal/`) and random cyclic covers (`lifts/`) do not get below 78 vertices for {4, 8, 16}:
  annealing stalls at one forbidden cycle (2026-11-29).
- Mixed-degree orderly search with minimal-counterexample pruning (`explorer/erdos64/mixed/`, 2026-11-30): ~2.2x per vertex,
  no faster than SAT; not pursued. See `explorer/erdos64/STRUCTURE.md` (PR 2823).
