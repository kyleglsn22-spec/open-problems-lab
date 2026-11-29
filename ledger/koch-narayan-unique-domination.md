---
problem: Koch–Narayan Conjecture 1 — a bipartite graph without isolated vertices, with a unique minimum dominating set, γ ≥ 2 and n ≥ 3γ, has at most m(n, γ) edges
source: https://arxiv.org/abs/2511.01719 (G. Koch, D. Narayan, "Maximal bipartite graphs with a unique minimum dominating set", v1, Conjecture 1); counterexample: Demonstrandum, https://github.com/demonstrandum-research/artifacts (RESULTS.md §11, problems/p2-factory/kills/koch-narayan, 2026)
lean_statement: Lab/KochNarayan/Main.lean (all definitions stated by us)
status: solved (formalized)
---

# Koch–Narayan bipartite bound for uniquely dominated graphs

## Statement
Conjecture 1 (2511.01719v1): if `G` is bipartite without isolated vertices, of order `n` and
domination number `γ`, has a unique minimum dominating set, `γ ≥ 2` and `n ≥ 3γ`, then
`|E(G)| ≤ m(n,γ) = 2γ + 2⌈γ/2⌉⌊γ/2⌋ + min{n − 3γ, 2⌈γ/2⌉ − ⌊γ/2⌋ + 1}(2⌈γ/2⌉ + 1)
+ ∑_{i=1}^{Φ} ((2⌈γ/2⌉ + 1) + ⌈i/2⌉)`, with `Φ = max(0, n − 3γ − 2⌈γ/2⌉ − ⌊γ/2⌋ + 1)` as printed.
It is the bipartite analogue of Fischermann et al.'s bound `C(n−γ, 2) − γ(γ − 2)`.

## Known results
| Bound or result | Reference | Checked by us? |
| --- | --- | --- |
| True for `γ = 2` and for `n = 3γ` | 2511.01719 | No |
| False: a 13-vertex bipartite graph with `γ = 4`, unique minimum dominating set and 22 edges, `m(13,4) = 21` (unique smallest counterexample by a `geng` sweep; single implementation, not replicated); further violations for `γ = 4, 5, 6` up to `n = 20` | Demonstrandum artifacts, RESULTS.md §11 | `n = 13` yes (KN-1) |

## Claims
| ID | Claim | Author (person + AI) | Status | Evidence |
| --- | --- | --- | --- | --- |
| KN-1 | Lean: Koch–Narayan Conjecture 1 is false under both readings of `Φ`. `G13` is bipartite with no isolated vertices, `γ(G13) = 4`, unique minimum dominating set `{0, 1, 8, 9}`, and 22 edges, while `m(13, 4) = 21` | Kyle + Claude, 2026-11-29 | proved, internal audit pass with notes | `not_kochNarayan_literal`, `not_kochNarayan_corrected` in `Lab/KochNarayan/Main.lean`; independent check `audit/koch_narayan_check.py` |

Statement notes for the Auditor:
- Bipartite is `G.Colorable 2`; no isolated vertices is `∀ v, ∃ w, G.Adj v w`; size is
  `G.edgeFinset.card`; uniqueness is `∃! D, IsDominatingSet G D ∧ D.card = dominationNumber G`.
- `mCore Φ n γ` is the printed formula over `ℤ` with `⌈γ/2⌉ = (γ+1)/2`, `⌊γ/2⌋ = γ/2` (natural
  division). `phiLiteral` is `Φ` as printed; `phiCorrected` reads it as
  `max(0, n − 3γ − (2⌈γ/2⌉ − ⌊γ/2⌋ + 1))`. Both are `0` at `(13, 4)`, so the sum is empty there.
- Proof route: `γ = 4` and uniqueness come from one kernel search over `2¹³` Boolean assignments
  (split into four cases on vertices 10 and 12 for memory): every dominating set has at least
  4 vertices, and any with exactly 4 contains `0, 1, 8, 9`. The edge count uses the handshake lemma.

## Dead ends
None.
