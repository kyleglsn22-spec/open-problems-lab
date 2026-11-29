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

## Claims
| ID | Claim | Author (person + AI/model) | Status | Evidence |
| --- | --- | --- | --- | --- |
| C64-1 | No cubic counterexample with at most 50 vertices: every connected cubic graph on at most 50 vertices has a cycle of length 4, 8 or 16 | Kyle + Claude Opus 5.5 | audited (exhaustive computer search, pass with notes) | `explorer/erdos64/` (cubgen.c, logs n32-42 to n50) |
| C64-2 | The same for 52 vertices | Kyle + Claude Opus 5.5 | draft (computer search, same audited code; shard reruns pending) | `explorer/erdos64/logs/n52-c*.json` |

Side fact found on the way (agrees with the literature as far as we know): the smallest cubic graphs with no 4- and no
8-cycle have 24 vertices (4 graphs; then 23 on 26, 251 on 28, 2,839 on 30), and every one of them has a 16-cycle.

## Log
- 2026-11-29: orderly generator `cubgen.c` (C4/C8/C16 pruning during generation), validated against OEIS counts,
  nauty `geng` and an independent Python checker. Exhaustive runs: no cubic counterexample on ≤ 52 vertices. Audit of ≤ 50: pass
  with notes (logs for 32 to 46 rerun with exactly 4, 8, 16 forbidden, as the audit asked). 54 cut into helper chunks
  (see `QUEUE.md`).

## Dead ends
- (none yet)
