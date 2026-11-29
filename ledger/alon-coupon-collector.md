---
problem: Alon's graph coupon-collector conjecture — among d-regular graphs on n vertices with (d+1) | n, the disjoint union of cliques K_{d+1} maximizes the expected coverage time cc(G)
source: https://arxiv.org/abs/2611.11345 (X. Deng, G. Wang, "Extremal graphs for Alon's graph coupon-collector conjecture", v1, Nov 2026; conjecture quoted from Alon, reference [2] there, Section 6, Remark 3; counterexample eq. (21))
lean_statement: Lab/AlonCoupon/Basic.lean (all definitions stated by us)
status: solved (formalized)
---

# Alon's graph coupon-collector conjecture

## Statement
On a finite simple graph without isolated vertices, all vertices start uncovered. Each step samples
a vertex uniformly; if it has uncovered neighbours, one of them, chosen uniformly, becomes covered.
`cc(G)` is the expected number of steps until all vertices are covered. Alon conjectured: if
`d + 1 ∣ n`, every `d`-regular `G` on `n` vertices has `cc(G) ≤ cc((n/(d+1)) K_{d+1})`.

## Known results
| Bound or result | Reference | Checked by us? |
| --- | --- | --- |
| False for every fixed `d ≥ 2`; for `d = 2` every extremal graph has all but at most six vertices in `C₄` components; smallest counterexample `cc(C₄ ⊔ C₅) > cc(3K₃)` | 2611.11345, Thm 1.1 and eq. (21) | `n = 9` yes (ALON-1) |
| For fixed `d` and bounded component order, unions of `K_{d,d}` are the unique maximizers for large `n` | 2611.11345, Thm 4.4 | No |

## Claims
| ID | Claim | Author (person + AI) | Status | Evidence |
| --- | --- | --- | --- | --- |
| ALON-1 | Lean: Alon's conjecture is false (with `cc` defined by the first-step recursion, i.e. the expected absorption time). `cc(3K₃) = 11167019/705600 ≈ 15.826` and `cc(C₄ ⊔ C₅) = 1083500084269/67212633600 ≈ 16.120` exactly | Kyle + Claude, 2026-11-29 | proved, internal audit pass with notes | `not_alonConjecture`, `cc_C45`, `cc_3K3` in `Lab/AlonCoupon/`; independent check `audit/alon_coupon_check.py` |

Statement notes for the Auditor:
- `cc` is defined by first-step analysis, not through a probability space: from a covered set
  `S ≠ V`, with `A(S)` the vertices having an uncovered neighbour,
  `E(S) = (n + ∑_{v ∈ A(S)} ∑_{u ∈ N(v) \ S} E(S ∪ {u}) / |N(v) \ S|) / |A(S)|` and `E(V) = 0`
  (the self-loop probability `1 − |A(S)|/n` is divided out). `ccFrom k` unrolls this `k` levels;
  `cc G = ccFrom G n ∅`. This is the standard expected absorption time of the covering chain;
  the Python check instead solves the full chain `(I − P)E = 1` with self-loops and agrees.
- `cliqueUnion n d` puts consecutive blocks of `d + 1` vertices into cliques; `AlonConjecture`
  adds `1 ≤ d` (no isolated vertices), which only weakens it.
- Proof route: a 512-entry table of `E(S)` (by bitmask) is checked by the kernel to be a fixed point
  of the recursion for each graph (eight kernel checks per table, split on vertices 0, 1, 2, to stay
  near 8 GB); `ccFrom_eq_of_fixed` then shows `ccFrom` agrees with it. Files: `Basic.lean`
  (definitions, generic lemma), `C45.lean`, `K3.lean`, `Main.lean`.

## Dead ends
None.
