---
problem: Sportiello's conjecture B_λ ≥ A_λ for digitally convex shapes (coloured 12-patterns versus 123-patterns with crosses)
source: A. Sportiello, "A simple (?) problem in permutation patterns", problem session in Oberwolfach Report 23/2018 (Enumerative Combinatorics), Oberwolfach Reports 15(2) (2018), pp. 1455–1457, doi 10.4171/OWR/2018/23; disproof: A. Ferudun, "A Counterexample to a Conjecture of Sportiello on Coloured Permutations in Convex Shapes", zenodo 10.5281/zenodo.23006715 (eulersolve OWR-16164-019, Sept 2026, AI-assisted, unrefereed), Theorem 2.1
lean_statement: Lab/Sportiello/Defs.lean (`DigitallyConvex`, `MeetsAllLines`, `countA`, `countB`, `SportielloConjecture`, `band`; our own definitions); proof Lab/Sportiello/Main.lean
status: disproved (formalized), internal audit pass (2026-11-30, PR 949 review)
---

# Sportiello: coloured permutations versus 123-patterns in convex shapes

## Statement
Cells are `(x, y)` with `x` the column (from the left) and `y` the row (from the top). A shape `λ ⊆ [n]^2` is
*digitally convex* if any two of its cells are joined inside `λ` by a path of unit steps using at most two of the four
directions N, S, E, W. A permutation `σ` is the set of cells `(i, σ(i))`; `S_λ` is the set of `σ` with all cells in `λ`.
- `A_λ` = number of `σ ∈ S_λ` with no `i₁ < i₂ < i₃`, `σ(i₁) < σ(i₂) < σ(i₃)`, `(i₃, σ(i₁)) ∈ λ`, `(i₁, σ(i₃)) ∈ λ`.
- `B_λ` = number of pairs `(σ, c)`, `σ ∈ S_λ`, `c : [n] → {red, blue}`, with no red pair (`i₁ < i₂`, `σ(i₁) < σ(i₂)`,
  both red, `(i₁, σ(i₂)) ∈ λ`) and no blue pair (`i₁ < i₂`, `σ(i₁) < σ(i₂)`, both blue, `(i₂, σ(i₁)) ∈ λ`).

Conjecture (Sportiello, p. 1456): `B_λ ≥ A_λ` for every digitally convex `λ`. For the full square `A = C_n` (Catalan)
and `B = C(2n, n)`.

## Known results
| Bound or result | Reference | Checked by us? |
| --- | --- | --- |
| False: band `{-3 ≤ y − x ≤ 4}` in `[7]^2`: `|S_λ| = 1066`, `A_λ = 536`, `B_λ = 515` | Ferudun, Theorem 2.1 | **Lean-checked (SP-1)**; Python `explorer/sportiello/check.py` |
| True for all 349,320 digitally convex shapes of side ≤ 6; at side 7 only the band and its transpose fail | Ferudun, Prop. 2.2 | No (C census) |
| `B_λ ≥ 2 A_λ` for shapes cut only at the top-left and bottom-right corners | Ferudun, Remark 2.3 | No |

## Claims
| ID | Claim | Author (person + AI) | Status | Evidence |
| --- | --- | --- | --- | --- |
| SP-1 | Lean: `¬ SportielloConjecture`, via Ferudun's band (digitally convex, side 7, `A = 536 > 515 = B`) | Kyle + Claude (Opus 5.5), 2026-11-30 (mathematics: Ferudun) | proved, internal audit pass (2026-11-30, PR 949 review) | `not_sportielloConjecture` in `Lab/Sportiello/Main.lean`; Python `explorer/sportiello/check.py` |

Statement notes for the Auditor:
- Indices are 0-based (`Fin n`); every condition is a comparison or a difference, so this is the same as `1..n`.
  The band is `x ≤ y + 3 ∧ y ≤ x + 4` with `x` the column, i.e. `-3 ≤ y − x ≤ 4`.
- Colour `true` is red. Ferudun §3 notes that swapping which colour carries which cross is a bijection on colourings,
  so this choice does not matter.
- `IsPath lam D l`: consecutive cells of `l` are unit steps in directions from `D`, all cells in `lam`.
  `DigitallyConvex` asks for `D` with `card D ≤ 2` and such a path from `p` to `q`, for all `p, q ∈ lam`.
- `SportielloConjecture` also assumes `MeetsAllLines` (λ meets every row and column, so it has side exactly `n`),
  which only weakens the conjecture and so strengthens the disproof.
- `countA`, `countB` count over `Equiv.Perm (Fin n)` (and `Fin n → Bool` for colourings) exactly as above.

How it is checked: `Enum.lean` proves (no computation) that a pruned depth-first count `pcount` equals the full sum over
all tuples whenever the pruning test is a necessary condition. `Transfer.lean` rewrites `countA band` and `countB band`
as such sums (permutations as bijective functions; for `B` the value and the colour of each position are enumerated
together) and proves the pruning tests necessary. The kernel then evaluates the pruned counts in 15 pieces
(`CountA*.lean`, `CountB*.lean`, split by the first entry), each under 4 GB in leanchecker. Digital convexity is an
explicit greedy staircase path for each pair of cells (`Convex.lean`).
