---
problem: TxGraffiti–Davila Conjecture 9 — if G is connected, cubic and diamond-free, then Z(G) ≤ γ(G) + 2
source: https://arxiv.org/abs/2406.19231 (R. Davila, "Another conjecture of TxGraffiti concerning zero forcing and domination in graphs", v2, Nov 2024, Conjecture 9); counterexample G14: Demonstrandum, https://github.com/demonstrandum-research/artifacts (RESULTS.md §5, problems/p2-factory/kills/davila-conj9, 2026)
lean_statement: Lab/ZeroForcing/Main.lean (all definitions stated by us)
status: solved (formalized)
---

# Davila's Conjecture 9: zero forcing vs domination in cubic diamond-free graphs

## Statement
Colour a set `S` of vertices blue. A blue vertex with exactly one white neighbour forces that
neighbour blue; `S` is a zero forcing set if repeating this colours every vertex. `Z(G)` is the
least size of a zero forcing set and `γ(G)` the domination number.
Conjecture 9 (TxGraffiti, Davila 2406.19231v2): if `G` is connected, cubic and diamond-free, then
`Z(G) ≤ γ(G) + 2`, and this bound is sharp. The paper proves the claw-free analogue.

## Known results
| Bound or result | Reference | Checked by us? |
| --- | --- | --- |
| `Z(G) ≤ γ(G) + 2` for connected cubic claw-free `G` | 2406.19231 | No |
| False: `G14` (two `K₃,₃`'s, one edge subdivided in each, the two subdivision vertices joined) is connected, cubic, triangle-free with `γ = 4`, `Z = 7`; a chain family gives `Z − γ = 3, 3, 4, 5` at `n = 14, 22, 30, 38` (computer) | Demonstrandum artifacts, RESULTS.md §5 | `G14` yes (TXG-9) |

## Claims
| ID | Claim | Author (person + AI) | Status | Evidence |
| --- | --- | --- | --- | --- |
| TXG-9 | Lean: Davila's Conjecture 9 is false. `G14` is connected, cubic and diamond-free (even as a non-induced subgraph), with `γ(G14) ≤ 4` and `Z(G14) ≥ 7` | Kyle + Claude, 2026-11-29 | proved, internal audit pass with notes | `not_davilaConjecture9` in `Lab/ZeroForcing/Main.lean`; independent check `audit/zero_forcing_check.py` |

Statement notes for the Auditor:
- `Blue G S` is the inductive closure of the forcing rule (`base`: `S ⊆ Blue`; `force`: a blue `v`
  adjacent to `w` all of whose other neighbours are blue makes `w` blue). Forcing is monotone, so
  this least fixed point is the usual final colouring regardless of the order of forces.
- `zeroForcingNumber` and `dominationNumber` are `sInf` of the achievable sizes.
- `DiamondFree` forbids a diamond as any subgraph (strongest reading); since `G14` is
  triangle-free it has no diamond under any reading. Only the inequality part of the conjecture is
  refuted (refuting it also refutes "and this bound is sharp" as stated).
- Proof route: `Z ≥ 7` uses forts (vertex sets no outside vertex has exactly one neighbour in).
  `not_blue_of_fort` shows a zero forcing set meets every nonempty fort; the 28 minimal forts are
  checked by the kernel, and a kernel search over `2¹⁴` Boolean assignments (split into four
  cases on two vertices for memory) shows every set meeting all of them has `≥ 7` elements.
  `γ ≤ 4` is the witness `{0, 3, 7, 10}`. The matching bounds `γ ≥ 4` and `Z ≤ 7` (witness
  `{0, 1, 3, 4, 7, 8, 11}`) are checked only in Python; the Lean proof does not need them.

## Dead ends
None.
