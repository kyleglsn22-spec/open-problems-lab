---
problem: Erveš–Tepeh conjecture: a cubic graph G on n vertices with c_ind(G) ≥ n/2 + 2 has γ₁,₂(G) ≤ c_ind(G)
source: https://arxiv.org/abs/2608.17851 (M. Knor, J. Sedlar, R. Škrekovski, "Counterexamples to two conjectures on (1,2)-domination in cubic graphs", v2, Aug 2026, Conjecture 2 and Definition 5); conjecture: Erveš and Tepeh (2026)
lean_statement: Lab/OneTwoDomination/Basic.lean (all definitions stated by us)
status: solved (formalized)
---

# Erveš–Tepeh conjecture on (1,2)-domination in cubic graphs

## Statement
A set `S` of vertices is `(1,2)`-dominating if every vertex outside `S` has a neighbour in `S` and
every vertex in `S` has at least two neighbours in `S`; `γ₁,₂(G)` is the least size of such a set.
`c_ind(G)` is the largest size of a vertex set that induces a 2-regular subgraph (disjoint cycles).
Conjecture (Erveš–Tepeh, as quoted in 2608.17851, Conjecture 2): if a cubic graph `G` of order `n`
has `c_ind(G) ≥ n/2 + 2`, then `γ₁,₂(G) ≤ c_ind(G)`.

## Known results
| Bound or result | Reference | Checked by us? |
| --- | --- | --- |
| `n/2 ≤ γ₁,₂(G) ≤ 3n/4` for connected cubic `G` | Fakhran et al. 2021 | No |
| False: the family `H(k)` (connected, cubic, order `16 + 4k`) has `c_ind = n/2 + 2` and `γ₁,₂ = n/2 + 3`; computer search finds non-trilobite violators from `n = 18` | 2608.17851 | `k = 1` yes (OT-1) |
| Their Conjecture 3 ("`γ₁,₂ > c_ind` iff trilobite") also fails via `H(k)` | 2608.17851 | No (needs the trilobite definition; not formalized) |

## Claims
| ID | Claim | Author (person + AI/model) | Status | Evidence |
| --- | --- | --- | --- | --- |
| OT-1 | Lean: the Erveš–Tepeh conjecture is false, even restricted to connected graphs. The 20-vertex graph `H(1)` is connected and cubic with `c_ind(H(1)) = 12 = 20/2 + 2` and `γ₁,₂(H(1)) = 13` | Kyle + Claude (Opus 5.5), 2026-11-28 | proved, internal audit pass with notes | `not_ervesTepehConjecture`, `gammaOneTwo_H`, `cInd_H` in `Lab/OneTwoDomination/Main.lean`; independent check `audit/one_two_domination_check.py` |

Statement notes for the Auditor:
- `H` is built from an explicit list of 30 edges; the vertex numbering (paper's names) is in the
  docstring of `Basic.lean`, and `audit/one_two_domination_check.py` rebuilds `H(1)` from the
  paper's Definition 5 by name and compares edge sets.
- `gammaOneTwo` is `sInf` of the achievable sizes; `cInd` is a `Finset.sup` over all vertex sets.
- `ErvesTepehConjecture` adds the hypothesis `G.Connected` (not in the quoted statement), so our
  refutation covers both readings. `n + 4 ≤ 2 * cInd G` is `c_ind ≥ n/2 + 2` without division.
- Proof route: `γ₁,₂ ≥ 13` and `c_ind ≤ 12` are nested Boolean kernel searches (local conditions at
  each vertex, pruned as soon as a vertex and its three neighbours are decided); the `γ₁,₂` search
  is split into seven case files to stay under CI memory. Witness sets give `γ₁,₂ ≤ 13`, `c_ind ≥ 12`.

## Dead ends
None.
