---
problem: Burckel's exact-distance higher-neighbourhood conjecture (Sullivan's survey, Conjecture 6.13): does every finite digraph with no directed cycle of length at most k have a vertex v with |N⁺_k(v)| ≥ |N⁺_{k−1}(v)|?
source: B. D. Sullivan, A Summary of Problems and Results related to the Caccetta–Häggkvist Conjecture, AIM 2006-13, arXiv:math/0605646, Conjecture 6.13 (attributed to an unpublished manuscript of S. Burckel); negative answer for every k ≥ 3: A. Ferudun, "Cyclic Counterexamples to the Exact-Distance Higher-Neighborhood Conjecture", zenodo 10.5281/zenodo.23445795 (eulersolve AIM-COMBINATORICS-0181, Oct 2026, AI-assisted, unrefereed), Theorem 1
lean_statement: Lab/Burckel/Main.lean (`walk`, `shell`, `GirthGT`, `BurckelConjecture`, `cay`; our own definitions)
status: false for k = 3 and k = 4 (formalized); false for all k ≥ 3 on paper; k = 2 (second-neighbourhood) open; internal audit pass (2026-11-30, PR 1111 review)
---

# Burckel: exact-distance shells in digraphs of large girth

## Statement
`N⁺_r(v)` is the set of vertices at shortest directed distance exactly `r` from `v`. The conjecture says that
directed girth `> k` forces a vertex whose `k`-th shell is at least as large as its `(k−1)`-th shell. For `k = 2`
this is Seymour's second-neighbourhood conjecture.

## Known results
| Bound or result | Reference | Checked by us? |
| --- | --- | --- |
| False for every `k ≥ 3`: `Cay(ℤ/n, {1, k, k+1})`, `n > k(k+1)`, girth `> k`, shells `2k−1 > k+1` at every vertex | Ferudun, Thm 1 | **k = 3 (n = 13) and k = 4 (n = 21) Lean-checked (BU-1)**; Python k ≤ 8 |
| Blow-ups give arbitrary degree and deficit `m(k−2)` | Ferudun, Cor. 4 | No |
| `k = 2` (Seymour's second-neighbourhood conjecture) | open | — |

## Claims
| ID | Claim | Author (person + AI) | Status | Evidence |
| --- | --- | --- | --- | --- |
| BU-1 | Lean: `¬ BurckelConjecture 3` and `¬ BurckelConjecture 4`, via `cay 3 13` and `cay 4 21` | Kyle + Claude (Opus 5.5), 2026-11-30 (mathematics: Ferudun) | proved, internal audit pass (2026-11-30, PR 1111 review) | `not_burckelConjecture_3`, `not_burckelConjecture_4` in `Lab/Burckel/Main.lean`; Python `explorer/burckel/check.py` |

Statement notes for the Auditor:
- `walk D l v w` (Bool) means there is a directed walk with exactly `l` arcs from `v` to `w`. It is defined by
  recursion on `l`: the length-0 walks are `v = w`, and a walk of length `l + 1` is a walk of length `l` followed
  by one arc.
- `shell D r v` = `{w | walk of length r exists, and no walk of length < r}`. This is shortest distance exactly
  `r`, which matches the survey's definition on p. 1.
- `GirthGT D k`: no closed walk of length `l`, `1 ≤ l ≤ k`. This is equivalent to "no directed cycle of length
  `≤ k`".
- `BurckelConjecture k` quantifies over every nonempty digraph on `Fin n`, given as any decidable relation (loops
  allowed, which only makes the hypothesis stronger). The examples are oriented graphs anyway: three distinct
  nonzero increments, and no digons because the girth is at least 4.
- The survey's wording does not fix `k`. We refute the fixed-`k` statement for `k = 3` and `k = 4`, which also
  refutes any version asserting it for all `k ≥ 3`.
