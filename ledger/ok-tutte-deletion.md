---
problem: Ok's Conjecture 7.2.1 (deleting a non-bridge edge never lowers acyclic orientations / spanning trees)
source: S. Ok, "Aspects of the Tutte polynomial", PhD thesis, DTU Compute PHD-2015 no. 384 (2016), Conjecture 7.2.1 (printed p. 92, §7.2); disproof: J. Chen, "Counterexamples to Three Conjectures of Ok on Tutte-Polynomial Deletion Ratios", hexagonmath 2610.00431 (Oct 2026, AI-assisted, unrefereed), §1
lean_statement: Lab/OkTutte/Defs.lean (`acyc`, `tau`, `Connected`, `Loopless`, `Conjecture721`; our own definitions); proof Lab/OkTutte/Main.lean, kernel counts in AcycG, AcycGDel, TauG, TauGDel, Conn
status: disproved (formalized), internal audit pass (2026-11-29, PR 814 review)
---

# Ok: acyclic orientations versus spanning trees under edge deletion

## Statement
For a connected loopless graph `G` (parallel edges allowed: Ok's thesis, §1 "Graphs and directed graphs") and an edge
`e` that is not a bridge, `a(G) / a(G − e) ≤ t(G) / t(G − e)`, where `a` counts acyclic orientations and `t` spanning
trees. Equivalently `a(G)/t(G) ≤ a(G − e)/t(G − e)`.

## Known results
| Bound or result | Reference | Checked by us? |
| --- | --- | --- |
| False: 3 vertices, `e = uv`, 4 parallel `uw`, 5 parallel `vw`: `a = 6, t = 29` versus `a = 4, t = 20` | Chen, hexagonmath 2610.00431, §1 | **Lean-checked (OK-1)** |
| False for simple planar 2-trees: `G_{6,7}` (16 vertices, 29 edges), ratio drops by 53/54 | Chen, Theorem 2 | No (counts by hand formulas; Python only) |
| Conjecture 7.2.2 (monotonicity of `T(G−e)/T(G)` on `x + y = 2`) fails by the same graphs; 7.2.3 fails on the diamond | Chen, §5 | No |

## Claims
| ID | Claim | Author (person + AI) | Status | Evidence |
| --- | --- | --- | --- | --- |
| OK-1 | Lean: `¬ Conjecture721`, via Chen's 3-vertex multigraph (`a(G) t(G−e) = 120 > 116 = a(G−e) t(G)`) | Kyle + Claude (Opus 5.5), 2026-11-29 (mathematics: Chen) | proved, internal audit pass (2026-11-29, PR 814 review) | `not_conjecture721` in `Lab/OkTutte/Main.lean`; Python brute force `explorer/ok-tutte/check.py` |

Statement notes for the Auditor:
- A multigraph on `Fin n` is a list of vertex pairs; list entries are distinct edges, so parallel edges count
  separately for spanning trees and must point the same way in an acyclic orientation (that is automatic).
  `G − e` is `List.eraseIdx`.
- Acyclic orientation: some ranking `r : Fin n → Fin n` increases along every arc (a topological order; with `n`
  vertices, ranks below `n` suffice), which is equivalent to having no directed cycle.
- Spanning tree: `n − 1` edges such that every nonempty proper vertex set is crossed by one of them (connected with
  `n − 1` edges ⇔ tree). `Connected` is the same crossing condition for all edges; it makes `e` a non-bridge.
- The conjecture is stated cross-multiplied (`a(G) t(G−e) ≤ a(G−e) t(G)`); both `t` values are positive for
  connected graphs, so this is equivalent to Ok's fraction form.
- All counts are `decide +kernel` over all `2^10` orientations / edge subsets; each file replays in leanchecker at
  ≤ 6 GB (`AcycG` is the largest). An earlier single-file version hit 10.7 GB because the final step made the
  kernel unfold `Fin.val ⟨0, _⟩` inside `acyc`; `Main.lean` now rewrites the index first.
