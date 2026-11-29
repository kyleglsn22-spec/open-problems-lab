---
problem: Gyárfás's path-partition conjecture (1989), four colours; smallest K_n witnessing p_path(4) > 4
source: https://arxiv.org/abs/2611.06362 (Liu–Wu, 4 Nov 2026); Li–Wang arXiv:2608.09895, Problem 5.3
lean_statement: Lab/PathPartition/FourColour.lean (`four_colours_five_paths`)
status: conjecture false for r = 4 (Liu–Wu, every n ≥ 118); ours: every n ≥ 64, Lean-checked
---

# Four colours, five paths: a smaller counterexample

## Statement
`p_path(r)` is the least `k` such that every `r`-edge-coloured complete graph has a vertex partition into at most `k`
monochromatic paths. Gyárfás conjectured `p_path(r) ≤ r`. This holds for `r = 2` (Gerencsér–Gyárfás) and `r = 3`
(Pokrovskiy). It is false for large `r` (Li–Wang) and for `r = 4` (Liu–Wu, on `K_n` for all `n ≥ 118`).

## Known results
| Result | Reference | Checked by us? |
| --- | --- | --- |
| `p_path(4) ≥ 5`, 4-colourings of `K_n` for every `n ≥ 118` (blow-up of `AG(2,3)`) | Liu–Wu 2611.06362, Thm 1.1 | Reproduced exactly (`explorer/path-partition/pp.py`) |
| `b_path(4) ≥ 8` on `K_{n,n}`, `n ≥ 60` | Liu–Wu, Thm 1.2 | No |
| `p_path(r) ≥ (1-o(1)) r log log r` | Li–Wang 2608.09895 | No |

Web search 2026-11-29: no later improvement of the 118.

## Claims
| ID | Claim | Author (person + AI/model) | Status | Evidence |
| --- | --- | --- | --- | --- |
| PP-1 | For every `n ≥ 64` there is a 4-edge-colouring of `K_n` with no partition into 4 monochromatic paths. It is the same `AG(2,3)` base as Liu–Wu, with class sizes `4, 17+w+e, 4, 1, 1, 4, 1, 22+w, 10` and inside colours `1,1,2,3,4,2,2,3,4`. This improves Liu–Wu's 118 to 64. | Kyle + Claude (Opus 5.5), 2026-11-29 | **Lean-checked** (standard axioms); internal audit pass with notes | `Lab/PathPartition/FourColour.lean`, `explorer/path-partition/` |

## Dead ends and open questions
- No inside-colour pattern of `AG(2,3)` (682 up to symmetry) gave a blow-up below 64 in local search. Allowing empty
  classes did not help either. This is heuristic, not a proof of optimality.
- No 4-colouring of `K_7` by cliques gave a 5-path blow-up. `K_8` was searched partially.
- Bipartite `K_{n,n}` (8 paths, `n ≥ 60`): not attempted.
