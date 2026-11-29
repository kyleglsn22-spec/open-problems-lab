---
problem: Gravier–Maffray–Mohar clique-partition conjecture — f(G) = w(G), i.e. the least number of colour sets over admissible list assignments equals the best clique-partition value
source: https://arxiv.org/abs/2611.07924 ("Clique partitions and distinct color sets in list colorings", v1, Nov 2026, Thm 1.3; conjecture: Gravier, Maffray, Mohar, Discrete Math. 2003, Conj. 1; extension: Wu, Zhang, Appl. Math. Lett. 2006, Conj. 2.5)
lean_statement: Lab/CliquePartition/Main.lean (all definitions stated by us)
status: disproved (formalized)
---

# Gravier–Maffray–Mohar clique-partition conjecture

## Statement
For a graph `G` on `n` vertices and `m ≥ n`, a list assignment is *admissible* if every list has `m` colours and the
lists of distinct non-adjacent vertices are disjoint. `N_L` counts the distinct colour sets `φ(V)` of proper
`L`-colourings; `f'(G, m) = min_L N_L`, and `f(G) = f'(G, n)` (GMM Lemma 1). `w(G, m)` is the least
`∏_{Q} C(m, |Q|)` over clique partitions `Q`. Always `f'(G, m) ≤ w(G, m)`. GMM conjectured `f(G) = w(G)`;
Wu–Zhang conjectured `f'(G, m) = w(G, m)` for all `m ≥ n`.

## Known results
| Bound or result | Reference | Checked by us? |
| --- | --- | --- |
| True for disjoint unions of cliques; `f(C₄) = 36`, `f(C₅) = 500` | GMM 2003 | No |
| False: `G₅,₄ = C₅[K₄]` has `f(G₅,₄) ≤ C(50,20) < C(20,8)² C(20,4) = w(G₅,₄)`; `G₅,₅` fails for every `m ≥ 25` | 2611.07924, Thm 1.3 | `G₅,₄` yes (GMM-1) |
| True for triangle-free graphs: `f'(G, m) = C(m,2)^ν m^{n−2ν}` | 2611.07924, Thm 1.6 | No |

## Claims
| ID | Claim | Author (person + AI) | Status | Evidence |
| --- | --- | --- | --- | --- |
| GMM-1 | Lean: the clique-partition conjecture (in the form `f'(G, n) = w(G, n)`) is false for `G₅,₄` on 20 vertices: `f'(G₅,₄, 20) ≤ C(50, 20) = 47129212243960 < 76882596160500 = C(20,8)² C(20,4) ≤ w(G₅,₄, 20)` | Kyle + Claude, 2026-11-29 | proved, internal audit pass with notes | `not_cliquePartitionConjecture`, `fPrime_le`, `w_ge` in `Lab/CliquePartition/Main.lean`; independent check `audit/clique_partition_check.py` (also finds `w = C(20,8)² C(20,4)` exactly) |

Statement notes for the Auditor:
- Colours are natural numbers; `fPrime`/`w` are `sInf` over the defining sets (both non-empty: the lists `L54`, the
  partition into singletons). `colourSets` is a `Set (Finset ℕ)` and `N_L` is its `Set.ncard` (finite here since it
  sits inside the 20-subsets of 50 colours).
- The conjecture is stated as `∀ n G, f'(G, n) = w(G, n)` (GMM's Conj. 1 via their Lemma 1, equivalently Wu–Zhang
  at `m = n`). We prove only `f' ≤ C(50,20)` and `w ≥ C(20,8)² C(20,4)`; that is all the refutation needs.
- Lower bound route: a clique of `C₅[K₄]` meets at most 2 classes (`C₅` is triangle-free, checked over all subsets
  of the 5 classes), so it has at most 8 vertices; the kernel checks a 21-entry table `minProd` with
  `minProd r ≤ C(20, s) · minProd (r − s)` for `1 ≤ s ≤ min(8, r)`, and multiset induction gives
  `∏ C(20, |Q|) ≥ minProd 20 = C(20,8)² C(20,4)`.

Novelty: AFTD cites 2611.07924 only for the definitions (admissible lists, colour sets, `f'`) and Thm 6.1, all
stated and unproved; nothing on Thm 1.3, `w`, the GMM/Wu–Zhang conjectures or `G₅,₄`.

## Dead ends
None.
