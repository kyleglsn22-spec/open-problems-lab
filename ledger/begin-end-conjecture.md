---
problem: Begin–End conjecture (Sambinelli, Nunes da Silva, Lee 2018)
source: https://arxiv.org/abs/2111.12168 (statement, Conjecture 4); refuted in https://doi.org/10.1016/j.disc.2026.115085
lean_statement: Lab/BeginEnd/Main.lean (`BeginEndConjecture`)
status: solved
---

# Begin–End conjecture

## Statement
A digraph `D` is *BE-diperfect* if every induced subdigraph `H` has the BE-property: for
every maximum stable set `S` of `H` there is a partition of `H` into vertex-disjoint
directed paths, each containing exactly one vertex of `S`, which is the first or last
vertex of the path. A *blocking odd cycle* is a super-orientation (digons allowed) of an
odd cycle `y0 y1 … y2k y0`, `k ≥ 1`, in which `y0` and `y1` are each a source or a sink.
Conjecture: `D` is BE-diperfect iff it has no induced blocking odd cycle.

## Known results
| Bound or result | Reference | Checked by us? |
| --- | --- | --- |
| True for locally in-semicomplete digraphs, and when the underlying graph is series-parallel or perfect | Sambinelli–Nunes da Silva–Lee 2018 | no |
| A minimal counterexample has stability number < n/2 | Freitas–Lee, arXiv:2111.12168 | no |
| True for stability number 2 | de Paula Silva–Nunes da Silva–Lee, EJC 31(2) 2024 #P2.43 | no |
| False: a family of counterexamples | Cai–Guo–Lei–Yang, Discrete Math. 349 (2026) 115085 | no (paywalled; we have not seen their construction or its size) |
| False: 8-vertex counterexample `D8`; no counterexample on ≤ 7 vertices | this lab, BE-1 | yes (Lean for `D8`; SAT for the size bound) |

## Claims
| ID | Claim | Author (person + AI/model) | Status | Evidence |
| --- | --- | --- | --- | --- |
| BE-1 | `D8` (8 vertices, 14 arcs, `S = {0,1,2}`) has no induced blocking odd cycle and is not BE-diperfect | Kyle + Claude (Opus 5.5), 2026-11-30 | Lean-checked; internal audit PASS (2026-11-30, PR 2438) | `Lab/BeginEnd/Main.lean`, `not_beginEndConjecture` |
| BE-1b | Every digraph on ≤ 7 vertices satisfies the conjecture; on 8 vertices every counterexample has stability number 3 and a digon; `D8` is minimal (all proper induced subdigraphs have the BE-property) | Kyle + Claude (Opus 5.5), 2026-11-30 | computer search (not Lean) | `explorer/begin-end/` |

The first disproof is Cai–Guo–Lei–Yang's. `D8` and the size bound come from our own
search; we do not know whether their family already contains an 8-vertex member.

## Log
- 2026-11-30: SAT/CEGAR search (`explorer/begin-end/sat.py`). UNSAT for every n ≤ 7 and
  every stability number (n = 7, α = 3 rechecked by brute force over all 7-vertex graphs).
  n = 8: α = 2, 4, 5 UNSAT; α = 3 gives `D8`; α = 3 with digons forbidden UNSAT.
  (α ≥ 4 = n/2 is also ruled out by Freitas–Lee.)
- 2026-11-30: Lean proof. No blocking cycle: the cycle length is at most 8 by injectivity,
  and lengths 3, 5, 7 are excluded by a kernel `decide` over vertex tuples, pruned along the
  cycle. Not BE: `{0,1,2}` is a maximum stable set (decide over all subsets). An `S`-BE
  path partition gives a successor map `f` (next vertex on its path) that follows arcs, is
  injective, never steps into an `S`-vertex that has a successor, never leads from one
  `S`-vertex to another, and reaches every vertex from or to an `S`-vertex in under 8 steps.
  A kernel `decide` over the 1944 arc-respecting maps shows none exists.

## Dead ends
- Building nauty `geng` in the sandbox was not possible; SAT replaced it.

## Why it fails (plain words)
Vertex 4 only touches the three stable vertices, so its path is just `4` plus one of them.
Vertex 6 has no incoming arcs (it must start its path) and vertex 5 has no outgoing ones
(it must end its path). Every way of starting at 6 runs out of room before reaching a
stable vertex at the far end, or strands 3, 5 and 7 without one.
