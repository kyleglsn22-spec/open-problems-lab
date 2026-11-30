---
problem: Heinig's Question 2 (Oberwolfach 2014): does every n-vertex graph (n odd, n ≥ 7) with minimum degree ≥ ⌈n/2⌉ contain a spanning copy of the "near-square" of C_n?
source: P. Heinig, problem session, Oberwolfach workshop Combinatorics (January 2014), Oberwolfach Reports 11 (2014), pp. 81–82; negative answer: A. Ferudun, "Dirac Graphs Without a Spanning Near-Square of an Odd Cycle: A Negative Answer to a Question of Heinig", zenodo 10.5281/zenodo.23004012 (eulersolve OWR-12861-021, Sept 2026, AI-assisted, unrefereed), Theorem 1.1
lean_statement: Lab/Heinig/Defs.lean (`SqAdj`, `Del1`, `Del2`, `H1`, `H2`, `HasSpanningCopy`, `HeinigQuestion`, `G7`; our own definitions); proof Lab/Heinig/Main.lean
status: negative answer (formalized for n = 7, both readings), internal audit pass (2026-11-30, PR 967 review)
---

# Heinig: spanning near-squares of odd cycles at the Dirac threshold

## Statement
`C_n²` is the square of the `n`-cycle (edges `{i, i+1}` and `{i, i+2}` mod `n`). Heinig's graph is obtained from it
by deleting "every other edge on the periphery" until exactly three consecutive vertices of degree 4 remain
(`n − 3` vertices of degree 3). Question: for every odd `n ≥ 7`, does every `n`-vertex graph with minimum degree at least
`⌈n/2⌉` contain a spanning copy of it? An affirmative answer would imply that such graphs are Hamilton-generated.

Two readings (Ferudun §2), `n = 2s + 1`:
- (R1) periphery = the `n`-circuit: delete `{2j, 2j+1}`, `0 ≤ j ≤ s − 2` (matches Heinig's thesis).
- (R2) periphery = the Möbius boundary `Q = (0, 2, 4, …, n−1, 1, 3, …, n−2)`: delete every other edge along `Q`,
  edges `{2k, 2k+2}` for even `k ≤ 2s − 4`.

## Known results
| Bound or result | Reference | Checked by us? |
| --- | --- | --- |
| Negative for every odd `n ≥ 7`, both readings: `K_{s+1,s}` plus a matching (or matching + one 2-path) in the larger side | Ferudun, Theorem 1.1 | **n = 7 Lean-checked (HE-1)**; general n: no |
| Negative for `n = 9` under every reading | Ferudun, Remark 3.5 | No |
| Question 1 (Hamilton-generation at the Dirac threshold) holds for large odd `n` | Hou–Yin 2025; Christoph–Nenadov–Petrova | No |

## Claims
| ID | Claim | Author (person + AI) | Status | Evidence |
| --- | --- | --- | --- | --- |
| HE-1 | Lean: `¬ HeinigQuestion H1` and `¬ HeinigQuestion H2`, via `G7` (`K_{4,3}` + matching `{0,1},{2,3}`, 4-regular, no spanning copy of `H1 7` or `H2 7`) | Kyle + Claude (Opus 5.5), 2026-11-30 (mathematics: Ferudun) | proved, internal audit pass (2026-11-30, PR 967 review) | `not_heinigQuestion_R1`, `not_heinigQuestion_R2` in `Lab/Heinig/Main.lean`; Python `explorer/heinig/check.py` |

Statement notes for the Auditor:
- `HasSpanningCopy H G` is: some bijection `φ` of the vertex set maps every `H`-edge to a `G`-edge.
- `HeinigQuestion H` quantifies over every odd `n ≥ 7` and every graph on `Fin n` with `(n+1)/2 ≤ degree`
  (`= ⌈n/2⌉` for odd `n`). Each reading's graph is unique up to symmetry, so the fixed representatives are enough.
- For `n = 7`: R1 deletes `{0,1}, {2,3}` (degree-4 vertices 4, 5, 6); R2 deletes `{0,2}, {4,6}` (degree-4 vertices
  1, 3, 5, consecutive on `Q`).
- The search over all 5040 relabellings reuses the verified pruned enumerator `pcount` (`Lab/Sportiello/Enum.lean`):
  the number of embeddings is 0.
