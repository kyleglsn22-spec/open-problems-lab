---
problem: Melnikov's valency-variety problem: does every graph G on n ≥ 2 vertices satisfy χ(G) > ⌈⌊w(G)/2⌋/(n − w(G))⌉, where w(G) is the number of distinct degrees?
source: problem of L. S. Melnikov recorded by V. G. Vizing (1968), listed in T. R. Jensen and B. Toft, Graph Coloring Problems (1995); negative answer: A. Ferudun, "A Negative Answer to Melnikov's Valency-Variety Problem", zenodo 10.5281/zenodo.23261539 (eulersolve OPG-46575, 2026, AI-assisted, unrefereed), Remark 3.3
lean_statement: Lab/Melnikov/Main.lean (`valencyVariety`, `MelnikovConjecture`, `G37`; our own definitions)
status: negative answer (formalized), internal audit pass (2026-11-30, PR 1010 review)
---

# Melnikov: chromatic number versus valency-variety

## Statement
The valency-variety `w(G)` is the number of distinct vertex degrees. Melnikov conjectured that every graph on
`n ≥ 2` vertices has `χ(G) > ⌈⌊w(G)/2⌋ / (n − w(G))⌉`. (Every graph on `n ≥ 2` vertices has two vertices of equal
degree, so `n − w(G) ≥ 1`.)

## Known results
| Bound or result | Reference | Checked by us? |
| --- | --- | --- |
| False: `F₃^(3) + K₁`, 37 vertices, `w = 30`, bound `⌈15/7⌉ = 3`, `χ = 3` | Ferudun, Remark 3.3 | **Lean-checked (ME-1)** |
| Further counterexample families | Ferudun | No |
| The weaker non-strict inequality χ(G) ≥ ⌈⌊w/2⌋/(n − w)⌉ | Yang–Zeng, arXiv:2610.09649 (cited in Ferudun v1.1) | No |

## Claims
| ID | Claim | Author (person + AI) | Status | Evidence |
| --- | --- | --- | --- | --- |
| ME-1 | Lean: `¬ MelnikovConjecture`, via the 37-vertex graph `G37` (`K_{6,7,3}` core plus pendant-type vertices; degrees `0,…,29` with `13` eight times) | Kyle + Claude (Opus 5.5), 2026-11-30 (mathematics: Ferudun) | proved, internal audit pass (2026-11-30, PR 1010 review) | `not_melnikovConjecture` in `Lab/Melnikov/Main.lean`; Python `explorer/melnikov/check.py` |

Statement notes for the Auditor:
- `MelnikovConjecture` quantifies over every `n ≥ 2` and every graph on `Fin n`. The ceiling is `Int.ceil` of a
  rational number, converted with `toNat` (the value is nonnegative), and compared strictly with
  `G.chromaticNumber : ℕ∞`. The strict `>` matches Ferudun's abstract and Jensen–Toft.
- `G37` is `fromRel` of the Boolean relation `adjB`, built from `lower i` (neighbours of `i` with smaller label).
  Labels: `0–5` = A, `6–12` = B, `13–15` = C, `16` = y₀, `17–21` = y₁,…,y₅, `22–27` = z₁,…,z₆, `28–35` = p₁,…,p₈, `36` isolated.
  The Python check rebuilds the graph by name and confirms the Lean labelling gives the same edge set.
- `valencyVariety G37 = 30` and the colouring's validity are kernel `decide` facts. χ ≤ 3 is enough for the
  refutation; χ ≥ 3 (a triangle) is noted in Python only.
