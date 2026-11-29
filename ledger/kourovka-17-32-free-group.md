---
problem: Kourovka Notebook 17.32 — for w ∈ F_n and φ ∈ Aut(F_n), if w, φ(w), …, φⁿ(w) generate F_n, must w, φ(w), …, φⁿ⁻¹(w) generate F_n?
source: https://arxiv.org/abs/2608.29219 (V. Ionin, A. Semidetnov, "On Some More Problems from the Kourovka Notebook", v1, Aug 2026, Section 8, Answer 8.2; problem: Kourovka Notebook 17.32)
lean_statement: Lab/FreeGroupCH/Main.lean (all definitions stated by us)
status: answered negatively (formalized)
---

# Kourovka 17.32: a Cayley–Hamilton question for free groups

## Statement
Over `ℤⁿ` the Cayley–Hamilton theorem shows that if `v, Av, …, Aⁿv` span then `v, …, Aⁿ⁻¹v` already span. Kourovka
17.32 asks the same for the free group `F_n`, an element `w` and an automorphism `φ`.

## Known results
| Bound or result | Reference | Checked by us? |
| --- | --- | --- |
| No for `n = 2`: `w = xy`, `φ(x) = yx`, `φ(y) = x`; `x = w⁻²φ²(w)`, `y = x⁻¹w`, but `π : F₂ → S₃` (`x ↦ (1 2 3)`, `y ↦ (2 3)`) maps `⟨w, φ(w)⟩` into a subgroup of order 2 | 2608.29219, Answer 8.2 | Yes (KN-1732) |

## Claims
| ID | Claim | Author (person + AI) | Status | Evidence |
| --- | --- | --- | --- | --- |
| KN-1732 | Lean: `KourovkaQuestion` (the "yes" answer, for all `n`, `w`, `φ ∈ MulAut (FreeGroup (Fin n))`) is false. `φ` is built from `FreeGroup.lift` with an explicit inverse (`x ↦ y`, `y ↦ xy⁻¹`); `x, y ∈ ⟨w, φw, φ²w⟩` by `group`; `⟨w, φw⟩ ≤ π⁻¹(Stab(2))`, which misses `x` | Kyle + Claude, 2026-11-29 | proved, internal audit pass (2026-11-29) | `not_kourovkaQuestion`, `closure_three`, `closure_two_ne_top` in `Lab/FreeGroupCH/Main.lean`; independent check `audit/free_group_ch_check.py` |

Statement notes for the Auditor:
- `F_n` is `FreeGroup (Fin n)`; `Aut(F_n)` is `MulAut`, with `(φ ^ i) w` the `i`-th iterate; "generate" is
  `Subgroup.closure (Set.range …) = ⊤` over `i < n + 1` (hypothesis) and `i < n` (conclusion).
- In Lean's `Equiv.Perm`, `(σ * τ) a = σ (τ a)`; we index points `0, 1, 2`, so `(1 2 3)` is `finRotate 3` and `(2 3)` is
  `swap 1 2`. The proof only needs that `π w` and `π (φ w)` fix the point `2` while `π x` does not.
- Josef Urban and Michael Kinyon's Kourovka experiment (github JUrban/kour1) lists this paper as prior work, without
  a Lean proof; AFTD has no entry for it.
