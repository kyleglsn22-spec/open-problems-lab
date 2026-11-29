---
problem: Solubilizer Conjecture A.1 — in a non-solvable group G, if Sol_G(x) ∩ Sol_G(y) is non-empty it contains a non-trivial normal subgroup of G
source: https://arxiv.org/abs/2412.16177 ("Mining Math Conjectures from LLMs: A Pruning Approach", v1, NeurIPS 2024 MATH-AI workshop, Appendix Conjecture A.1); counterexample: Demonstrandum, https://github.com/demonstrandum-research/artifacts (RESULTS.md §7, problems/p2-factory/kills/solubilizer-a1, 2026)
lean_statement: Lab/Solubilizer/Main.lean (all definitions stated by us)
status: solved (formalized)
---

# Solubilizer Conjecture A.1

## Statement
For a finite group `G` and `x ∈ G`, the solubilizer is `Sol_G(x) = {y ∈ G | ⟨x, y⟩ is soluble}`.
Conjecture A.1 (LLM-generated, 2412.16177v1; the paper's experiments in general searched
"non-solvable (or in some cases just simple) groups of order up to 1,000,000"): if `G` is non-solvable and `Sol_G(x) ∩ Sol_G(y)` is non-empty, then it
contains a non-trivial normal subgroup of `G`.

## Known results
| Bound or result | Reference | Checked by us? |
| --- | --- | --- |
| `Sol_{A₅}` of a 5-cycle is its normalizer `D₁₀` (implicit in the solubilizer literature) | arXiv:2309.09104 and references | Partly (SOL-1 shows a needed piece: an involution outside it) |
| False in `A₅` with `x` a 5-cycle and `y = x` or `y = x²` | Demonstrandum artifacts, RESULTS.md §7 | Yes (SOL-1) |
| The soluble radical is `R(G) = {x : Sol_G(x) = G}`; so A.1 fails in every non-abelian simple group for every `x ≠ 1` (with `y = x`) | Guralnick–Kunyavskii–Plotkin–Shalev, J. Algebra 2006 | No |

Weight: the refutation follows at once from the known characterisation above, so the mathematical
content is minimal; our contribution is the formal proof. The variant "contains a non-trivial
subgroup normal in the intersection" is not refuted (here the intersection is `D₁₀ ⊇ C₅`).

## Claims
| ID | Claim | Author (person + AI) | Status | Evidence |
| --- | --- | --- | --- | --- |
| SOL-1 | Lean: Conjecture A.1 is false, both for distinct `x ≠ y` and for all pairs. In `A₅` with `x = (0 1 2 3 4)`, `y = x²`, the intersection contains `1` but no non-trivial normal subgroup | Kyle + Claude, 2026-11-29 | proved, internal audit pass with notes | `not_conjectureA1`, `not_conjectureA1AllPairs` in `Lab/Solubilizer/Main.lean`; independent check `audit/solubilizer_check.py` |

Statement notes for the Auditor:
- `Sol x` uses `Subgroup.closure {x, y}` and Mathlib's `Group.IsSolvable`; groups are finite
  (`[Finite G]`), as in the paper.
- Proof route: Mathlib's `alternatingGroup.isSimpleGroup_five` makes any non-trivial normal
  subgroup `⊤`; `A₅` is non-soluble because simple and non-commutative
  (`IsSimpleGroup.comm_iff_isSolvable`). The involution `g = (1 2)(3 4)` is outside `Sol(x)`:
  `x`, `g`, `xg` have orders 5, 2, 3, so `30 ∣ |⟨x, g⟩|`; index 2 would make it normal, so
  `⟨x, g⟩ = A₅`. `1` lies in every solubilizer (cyclic subgroups are soluble), so the intersection
  is non-empty. That `Sol(x)` is the normaliser `D₁₀` of `⟨x⟩` is checked only in Python.

## Dead ends
None.
