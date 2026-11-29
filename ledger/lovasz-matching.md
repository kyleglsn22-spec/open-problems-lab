---
problem: Lovász's 1975 conjecture — every r-partite r-uniform hypergraph with an edge has r − 1 vertices whose deletion reduces the matching number (implies Ryser's conjecture)
source: https://arxiv.org/abs/2506.21286 (A. Abiad, F. Garbe, X. Povill, C. Spiegel, "Infinitely many counterexamples to a conjecture of Lovász", 2025; first counterexample: Clow, Haxell, Mohar, arXiv:2505.05339, Combinatorica)
lean_statement: Lab/LovaszRyser/Main.lean (all definitions stated by us)
status: disproved for r = 3 (formalized)
---

# Lovász's matching-reduction conjecture

## Statement
Every `r`-partite `r`-uniform hypergraph with at least one edge contains `r − 1` vertices whose deletion reduces the
matching number. True for `r = 2` (Kőnig). It implies Ryser's conjecture `τ ≤ (r − 1)ν`, which is open for small `r ≥ 4` (a 2026 preprint claims counterexamples for very large `r`).

## Known results
| Bound or result | Reference | Checked by us? |
| --- | --- | --- |
| False for `r = 3`: line hypergraphs of the 102-vertex Biggs–Smith graph and the 168-vertex graph F168D | Clow–Haxell–Mohar 2505.05339 (Combinatorica 46(4), 2026) | No |
| False for `r = 3` via the infinite family `GP(5k + 11, 2)` (smallest: 22 vertices, so 33 hypergraph vertices); quartic counterexamples for `r = 4`; a cubic Cayley example on 36 vertices | Abiad–Garbe–Povill–Spiegel 2506.21286 | `GP(11, 2)` yes (LOV-1) |
| No cubic graph on at most 20 vertices has the line-hypergraph property | 2505.05339 (computer) | No |

## Claims
| ID | Claim | Author (person + AI) | Status | Evidence |
| --- | --- | --- | --- | --- |
| LOV-1 | Lean: Lovász's conjecture is false for `r = 3`. In the line hypergraph of `GP(11, 2)` (33 vertices, 22 edges, 3-partite via a Tait colouring) the matching number is at most 8 (`α(GP(11,2)) ≤ 8`), and after deleting any set of at most two vertices it is still at least 8 | Kyle + Claude, 2026-11-29 | proved, internal audit pass with notes | `not_lovaszConjecture3` in `Lab/LovaszRyser/Main.lean`; independent check `audit/lovasz_check.py` |

Statement notes for the Auditor:
- `IsPartiteUniform r E`: some `f : Fin m → Fin r` has `e.card = r` and `e.image f = univ` for every edge
  (exactly one vertex in each part). `matchingNumber E` is the largest size of a pairwise-disjoint subfamily (a
  `Finset.sup` over the powerset). `deleteVerts E S` keeps the edges disjoint from `S`. `LovaszConjecture3` allows
  sets of at most 2 vertices, which only weakens the conjecture.
- Proof route: `α ≤ 8` because each vertex lies in exactly 5 of the 11 five-rung segments and each segment (a fixed
  10-vertex pattern, mapped by `pv`) has independence number at most 4 (a Bool check over its 1024 subsets), so
  `5α ≤ 44`; a matching of stars gives an independent set of centres. For the deletions, 71 independent 8-sets
  (`cands`) cover all 33 × 33 edge pairs (Bool kernel check), and the stars of such a set form a matching avoiding `S`.

## Dead ends
None.
