---
problem: Kempton–Muthuprakash–Zaitzeff Conjecture 1: if G is not the star S_n, is max{h(G), h(Gᶜ)} ≤ h(K₃ ∨ E_{n−3}), where h is the Cheeger constant?
source: M. Kempton, S. Muthuprakash, X. Zaitzeff, "Nordhaus–Gaddum upper bounds for graph connectivity parameters", arXiv:2606.12751v1 (June 2026), §4.1, Conjecture 1; counterexamples: K. Özdemir, "Counterexamples to a Nordhaus–Gaddum conjecture for the Cheeger constant", zenodo 10.5281/zenodo.23685915 (Oct 2026, AI-assisted, unrefereed)
lean_statement: Lab/CheegerNG/Main.lean (`cut`, `vol`, `ratio`, `cheeger`, `IsStar`, `K3E`, `KZMConjecture`; our own definitions)
status: false (formalized for n = 5, 7, 9); internal audit pending
---

# A Nordhaus–Gaddum bound for the Cheeger constant

## Statement
`h(G) = min_{∅ ≠ X ⊊ V} |∂(X, X̄)| / min{vol X, vol X̄}`, with `vol X` the sum of degrees in `X`. The authors
noticed that generalized stars `K_r ∨ E_s` (`r` dominating vertices) have large Cheeger constants. They
conjectured that, apart from the star itself (where `h = 1`), `K₃ ∨ E_{n−3}` maximizes `max{h(G), h(Gᶜ)}`.

## Known results
| Bound or result | Reference | Checked by us? |
| --- | --- | --- |
| False: `h(K₅) = 3/4 > 5/7`, `h(K₇) = 2/3 > 3/5`, `h(K₉) = 5/8 > 3/5`, `h(K₁₃) = 7/12 > 19/33` (complement edgeless, `h = 0`) | Özdemir | **n = 5, 7, 9 Lean-checked (CNG-1)**; Python n ≤ 14 |
| More violators: the kite `K₉` plus a pendant edge (n = 10), five graphs on 7 and 9 vertices | Özdemir | No |
| Closed formula for `h(K₃ ∨ E_{n−3})` | KZM §4.1 | Python agrees for 4 ≤ n ≤ 14 |

## Claims
| ID | Claim | Author (person + AI) | Status | Evidence |
| --- | --- | --- | --- | --- |
| CNG-1 | Lean: `¬ KZMConjecture`, three ways (`K₅`, `K₇`, `K₉`) | Kyle + Claude (Opus 5.5), 2026-11-30 (counterexample: Özdemir) | proved, internal audit pending | `not_KZMConjecture`, `not_KZMConjecture_7`, `not_KZMConjecture_9` in `Lab/CheegerNG/Main.lean`; Python `explorer/cheeger-ng/check.py` |

Statement notes for the Auditor:
- `cut G X` counts ordered pairs `(x, y)` with `x ∈ X`, `y ∉ X` adjacent. That is the number of edges across.
  `vol G X = ∑_{v ∈ X} deg v`.
- `ratio` uses ℚ division with `x / 0 = 0`. Only `0/0` can occur, because the cut is at most each volume. This
  matches the paper's convention `h = 0` for disconnected graphs.
- `cheeger` is the minimum of `ratio` over all nonempty proper subsets (`Finset.inf'`). The proof only uses
  "`cheeger ≤ ratio X`" for a witness `X`, and "`q ≤ cheeger`" from a check over every subset.
- `IsStar G` means some centre is adjacent to every other vertex and there are no other edges. `K_n` (n ≥ 3) is
  not a star, and neither is its complement (edgeless).
- `KZMConjecture` excludes both `G = S_n` and `Gᶜ = S_n`. The paper only writes `G ≠ S_n`, but literally the star's
  complement `K_{n−1} ∪ K_1` would then refute it trivially (`h(S_n) = 1`); Özdemir also treats that case as
  presumably excluded. The extra hypothesis only weakens the statement, and `K_n` still violates it.
- Every known violator (complete graphs) has a disconnected complement, so the reading where both `G` and `Gᶜ` must
  be connected is still open.
- `K3E n` is `fromRel (u < 3)`: vertices 0, 1, 2 are adjacent to all others, and no other edges.
- The conjecture is stated for `n ≥ 4`, the range of the paper's data.
