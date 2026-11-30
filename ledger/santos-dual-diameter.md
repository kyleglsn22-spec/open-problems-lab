---
problem: Santos's question (Oberwolfach 2012): does every triangulated surface with boundary on n vertices have dual diameter at most n − 3, i.e. is f̄(2, n) ≤ n − 3?
source: F. Santos, problem session, Oberwolfach workshop Triangulations (2012), Oberwolfach Reports 9 (2012), p. 1480, problem 9; negative answer: A. Ferudun, "A Negative Answer to a Question of Santos on the Dual Diameter of Surfaces with Boundary", zenodo 10.5281/zenodo.23072344 (eulersolve OWR-11786-023, Oct 2026, AI-assisted, unrefereed), Theorem 1.1(a); the same complex appears in M. Holmes (2018), Fig. 4, not identified as a surface
lean_statement: Lab/Santos/Main.lean (`IsSurface`, `HasBoundary`, `dualGraph`, `SantosQuestion`, `M7`; our own definitions)
status: negative answer (formalized for n = 7), internal audit pass (2026-11-30, PR 1044 review)
---

# Santos: dual diameter of triangulated surfaces with boundary

## Statement
The dual graph of a triangulated surface has the triangles as vertices, two triangles adjacent when
they share an edge. Santos recalled that closed surfaces satisfy the Hirsch-type bound `n − 3` and
asked whether surfaces with boundary do too.

## Known results
| Bound or result | Reference | Checked by us? |
| --- | --- | --- |
| No: `M7` (projective plane minus two open triangles, 7 vertices, 10 triangles) has dual diameter 5 > 4 | Ferudun, Thm 1.1(a), who notes that Holmes (2018, Prop. 39, Fig. 4) already gives this complex and so implicitly a negative answer, without observing that it is a surface or mentioning Santos's question | **Lean-checked (SA-1)** |
| `f̄(2, n) ≥ n − 3 + ⌊(n − 2)/5⌋` (glued copies of `M7`) | Ferudun, Thm 1.1(b) | No |
| `f̄(2, n) ≤ max(n − 3, 2n − 8)`; Holmes: `≤ max(2n − 10, n − 2)` | Ferudun, Thm 1.1(d); Holmes 2018 | No |
| `f̄(2, n) = n − 2` for `7 ≤ n ≤ 10`; `M7` the only counterexample on ≤ 7 vertices | Ferudun, Thm 1.2 (computer-assisted) | No |

## Claims
| ID | Claim | Author (person + AI) | Status | Evidence |
| --- | --- | --- | --- | --- |
| SA-1 | Lean: `¬ SantosQuestion`, via `M7`: it is a surface with boundary on `Fin 7`, and `dist 012 346 = 5` in the dual graph | Kyle + Claude (Opus 5.5), 2026-11-30 (mathematics: Ferudun) | proved, internal audit pass (2026-11-30, PR 1044 review) | `not_santosQuestion`, `M7_isSurface`, `dist_X_Y` in `Lab/Santos/Main.lean`; Python `explorer/santos/check.py` |

Statement notes for the Auditor:
- `IsSurface K` follows Ferudun's Definition 2.1. It has four parts: every face has 3 vertices; every vertex of
  `Fin n` is used; the 1-skeleton is connected; and every vertex link is a path with at least one edge or a cycle.
- The link condition is stated with a witness list `a₀, …, a_k` of the link vertices, with no repeats. The link
  edges (`ab` with `vab` a triangle) must be exactly the consecutive pairs (path, `k ≥ 1`) or exactly the
  cyclically consecutive pairs (cycle, `k ≥ 2`). The witnesses for `M7` are the lists printed in Ferudun §3.
- `HasBoundary`: some edge (two distinct vertices) lies in exactly one triangle. For `M7` that is `02`.
- `SantosQuestion`: for all `n ≥ 3`, every surface with boundary on `Fin n` and any two triangles `S, T` satisfy
  `dist S T ≤ n − 3` (Mathlib's `SimpleGraph.dist` on the dual graph). The dual graph has the triangles of `K`
  as vertices, adjacent when they share exactly two vertices.
- The lower bound `dist 012 346 ≥ 5` uses the breadth-first layers of Ferudun §3. Each dual edge raises the layer
  by at most 1 (checked over all pairs by kernel `decide`), and induction along a shortest walk finishes it. The
  upper bound uses the explicit path 012, 123, 235, 245, 246, 346.
