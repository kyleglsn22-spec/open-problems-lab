---
problem: Deaconescu's conjecture — if, for a fixed positive integer k, at least half of the elements of a finite group G have order k, then G is soluble
source: https://arxiv.org/abs/2602.19340 (R. McCulloch, T. Y. Lee, "Finite groups with many elements of the same order", v2, Mar 2026, Prop. 2.3; conjecture: M. Deaconescu, Kourovka Notebook Problem 21.43, as cited there)
lean_statement: Lab/Deaconescu/Main.lean (all definitions stated by us)
status: disproved (formalized); true for k a power of a prime p > 3 and for k = 1, 2, 3, 4 (2602.19340, not formalized)
---

# Deaconescu's conjecture on many elements of the same order

## Statement
Let `G` be a finite group and `k ≥ 1`. If at least half of the elements of `G` have order exactly `k`, then `G` is
soluble.

## Known results
| Bound or result | Reference | Checked by us? |
| --- | --- | --- |
| True for `k = 1, 2` (Wall; Berkovich; Liebeck–MacHale) | cited in 2602.19340 | No |
| True for `k = 3, 4` and for `k` a power of a prime `p > 3` | 2602.19340, Thm 1.2 | No |
| False for `k = 6`: `A₅ × C₆ⁿ`, ratio → `36/60 = 3/5`; also `k = 10, 15` (from `A₅`), `k = 8` (from `M₁₀`), and every `k > 4` divisible by 2 or 3 | 2602.19340, Prop. 2.3, Ex. 3.7 | `k = 6` yes, with our own group `S₅ × C₆³` (DC-1) |
| Every `k > 1` has a non-soluble group with at least `2/15` of its elements of order `k` | 2602.19340 | No |

## Claims
| ID | Claim | Author (person + AI) | Status | Evidence |
| --- | --- | --- | --- | --- |
| DC-1 | Lean: `DeaconescuConjecture` is false. In `G = S₅ × C₆³` (order `25920`), exactly `13482` elements have order `6` (`2 · 13482 ≥ 25920`), and `G` is not soluble because `S₅ ↪ G`. Count: `orderOf x = 6 ↔ x⁶ = 1 ∧ x² ≠ 1 ∧ x³ ≠ 1`; every `c ∈ C₆³` has `c⁶ = 1`; the fibre over `a ∈ S₅` has `182, 208, 189, 216` or `0` elements according to the order of `a` (`1, 2, 3, 6`, other); kernel sums over the `120` permutations | Kyle + Claude, 2026-11-29 | proved, internal audit pass (2026-11-29) | `not_deaconescuConjecture`, `count_order_six`, `card_G`, `not_isSolvable_G` in `Lab/Deaconescu/Main.lean`; independent brute force `audit/deaconescu_check.py` |

Statement notes for the Auditor:
- "Order `k`" is read as exact order (`orderOf g = k`), which is the conjecture's wording. The paper's abstract says
  "more than half"; our count is strictly more than half (`13482 > 12960`), so both readings fail.
- The paper's own family is `A₅ × C₆ⁿ` (`n ≥ 3` works: `36·6ⁿ − 21·3ⁿ − 16·2ⁿ + 1 ≥ 30·6ⁿ`). We used `S₅`
  because Mathlib already has `Equiv.Perm.not_isSolvable_fin_5`; the mechanism is the same (`66/120` elements of
  `S₅` have order dividing `6`).
- Solubility is Mathlib's `Group.IsSolvable`.
