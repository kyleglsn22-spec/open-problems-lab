---
problem: Lin–Wimmer rank-minimization conjecture (Roth's similarity theorem) — min_X rank(AX − XB − C) = min_{P ∈ GL(m+n, K)} rank(P M_C − M_0 P), M_C = [[A, C], [0, B]], M_0 = [[A, 0], [0, B]]
source: https://arxiv.org/abs/2609.07113 (S. Shi, J. Zhang, Y. Zhang, "A 3×3 counterexample to Lin and Wimmer's rank-minimization conjecture associated with Roth's similarity theorem", v1, Sep 2026, Section 3; conjecture: M. Lin, H. K. Wimmer, Bull. Aust. Math. Soc. 84 (2011) 441–443)
lean_statement: Lab/LinWimmer/Main.lean (all definitions stated by us)
status: disproved (formalized)
---

# Lin–Wimmer rank-minimization conjecture

## Statement
Roth's similarity theorem says `AX − XB = C` is solvable iff `M_C` and `M_0` are similar. Lin and Wimmer conjectured
that, for every field `K` and all `A ∈ K^{m×m}`, `B ∈ K^{n×n}`, `C ∈ K^{m×n}`,
`α := min_X rank(AX − XB − C)` equals `γ := min_{P ∈ GL(m+n, K)} rank(P M_C − M_0 P)`. Always `γ ≤ α` (take
`P = [[I, X], [0, I]]`), with `γ = 0 ⇔ α = 0`.

## Known results
| Bound or result | Reference | Checked by us? |
| --- | --- | --- |
| `α = γ` over `ℂ` when every common eigenvalue of `A`, `B` is nonderogatory for one of them, or semisimple for both | Ferrante–Wimmer, Thm 1.5 (cited in 2609.07113) | No |
| False: `A = B = J₂(0) ⊕ J₁(0)`, `C = diag(1, 0, 1)` gives `α = 2`, `γ = 1`, over every field | 2609.07113, Section 3 | Yes over `ℚ` (LW-1) |
| Over `ℂ`, `α = γ` whenever `min(m, n) < 3`, so `3 × 3` is minimal | 2609.07113, Prop. 4.3 | No |

## Claims
| ID | Claim | Author (person + AI) | Status | Evidence |
| --- | --- | --- | --- | --- |
| LW-1 | Lean (over `ℚ`): `LinWimmerConjecture` is false. Every `AX − XA − C` has rank `≥ 2` (the `2 × 2` minors on rows/columns `{1,3}` and `{2,3}` are `1 − x₂₁` and `x₂₁`), so `α ≥ 2`; the paper's `P₀` (explicit inverse given) makes `P₀ M_C − M₀ P₀` the single matrix unit `E_{2,5}`, rank `≤ 1`, so `γ ≤ 1` | Kyle + Claude, 2026-11-29 | proved, internal audit pass (2026-11-29) | `not_linWimmerConjecture`, `two_le_rank`, `diff_eq`, `gamma_le_one` in `Lab/LinWimmer/Main.lean`; independent check `audit/lin_wimmer_check.py` |

Statement notes for the Auditor:
- `α` and `γ` are `sInf` of the sets of attained ranks (natural numbers, sets nonempty), i.e. true minima.
- The block matrices are `Matrix.fromBlocks` on `Fin m ⊕ Fin n`; `P` ranges over `GL (Fin m ⊕ Fin n) K`.
- The conjecture quantifies over all fields `K : Type`; we refute it at `K = ℚ`, `m = n = 3`. The paper's example works
  over every field; we did not formalize that, nor `γ = 1` exactly (only `γ ≤ 1 < 2 ≤ α` is needed).
