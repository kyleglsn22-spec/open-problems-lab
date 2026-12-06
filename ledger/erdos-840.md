---
problem: Erdős #840 (largest quasi-Sidon subset of {1,…,N})
source: https://www.erdosproblems.com/840
lean_statement: FormalConjectures/ErdosProblems/840.lean (`Erdos840.IsQuasiSidonConstant`, `erdos_840`)
status: parked (upper bound QS-1 done; lower bound parked 2026-12-06)
---

# Erdős #840: quasi-Sidon sets

## Statement
`A ⊆ {1,…,N}` with `|A| = k` is *quasi-Sidon* if `|A+A| = (1+o(1))·C(k,2)` (the sumset includes the sums `a+a`).
Let `f(N)` be the largest size of a quasi-Sidon subset of `{1,…,N}`. How does `f(N)` grow? In the
formal-conjectures version: find the least upper bound of the constants `c` for which there are quasi-Sidon
sets `A_N ⊆ [1,N]` with `|A_N| ~ c√N`.

## Known results
| Bound or result | Reference | Checked by us? |
| --- | --- | --- |
| `c ≥ 2/√3 ≈ 1.1547` (Sidon set `B ⊆ [1,N/3]` plus `N − B`) | Erdős 1981; Erdős–Freud 1991 | read via secondary sources |
| `c ≤ 2` | Erdős 1981; Erdős–Freud 1991 | Lean proof upstream (`erdos_freud_upper`) |
| `c ≤ (1/4 + 1/(π+2)²)^(−1/2) ≈ 1.8639` | Pikhurko, Discrete Math. 306 (2006), Thm 3 | not yet |
| `c ≤ √(100/29) ≈ 1.85695`, Lean | Sullivan, github.com/Sully2490/erdos-840 (Dec 2026) | README and REPORT read |
| `c ≲ 1.768` "follows" from Cloninger–Steinerberger `C ≥ 1.28` via a weak-limit step, stated but not proved or formalised | same repo, README | the idea is the starting point of QS-1 below |
| `C_1a ≥ 131/100`, Lean against formal-conjectures `Constant1a.C1a` | Akhtyamov, PALOMAR-2026-11-27-000088 v2 | listed on Tao's table without an asterisk |

## Claims
| ID | Claim | Author (person + AI/model) | Status | Evidence |
| --- | --- | --- | --- | --- |
| QS-1 | Every quasi-Sidon constant satisfies `c² · C_1a ≤ 4`. With `C_1a ≥ 131/100` this gives `c ≤ 20/√131 ≈ 1.74741`. | Christopher Gilson + Claude | audited (PR 4608); Lean-checked (`c² · C1a ≤ 4` unconditional; the numeric bound uses Akhtyamov's Lean theorem `C1a ≥ 131/100` as a hypothesis, see note) | `Lab/Erdos840/Bridge.lean` (`sq_mul_C1a_le`, `le_of_C1a_ge`), `Lab/Spec.lean`; hand proof below; `explorer/erdos840/check_finite.py` |

### QS-1, hand proof (finite, no weak limits)
**Finite lemma.** Let `A ⊆ {1,…,N}` with `|A| = k`, let `E = C(k+1,2) − |A+A| ≥ 0` (the number of "lost" sums),
and let `h ≥ 1` be an integer. Suppose `C` is admissible for constant 1a: `C (∫_{−1/4}^{1/4} f)² ≤ sup_{|t|≤1/2} (f∗f)(t)`
for every non-negative `f ∈ L²`. Then
`C · k² ≤ 4 (N + h) (1 + E/h)`.

*Proof.* Put `g = Σ_{a∈A} 1_{[a, a+h)}`. It is supported in `[0, N+h]`. Rescale with `L = 2(N+h)` and
`f(x) = g(L(x + 1/4))`, which is supported in `[−1/4, 1/4]`, bounded and so in `L²`. Then `∫ f = kh/L` and
`(f∗f)(t) = (1/L)·(g∗g)(L(t + 1/2))`. It remains to show `(g∗g)(z) ≤ 2h² + 2hE` for every real `z`.

Write `φ(s) = ∫ 1_{[0,h)}(z − s − y) 1_{[0,h)}(y) dy` for an integer `s`. Then `0 ≤ φ(s) ≤ h`, and
`Σ_{s∈ℤ} φ(s) = ∫ 1_{[0,h)}(y) · #{s ∈ ℤ : 0 ≤ z − s − y < h} dy = h·h`, because a half-open interval of length
`h` holds exactly `h` integers. Let `n(s)` be the number of ordered pairs `(a, b) ∈ A²` with `a + b = s`, and
`u(s)` the number of unordered pairs (with `a = b` allowed). Then `n(s) ≤ 2u(s)`, and
`Σ_s (u(s) − 1)_+ = C(k+1,2) − |A+A| = E`. So `n(s) ≤ 2·[u(s) > 0] + 2(u(s) − 1)_+`, and
`(g∗g)(z) = Σ_{a,b} φ(a+b) = Σ_s n(s) φ(s) ≤ 2 Σ_s φ(s) + 2h Σ_s (u(s) − 1)_+ = 2h² + 2hE`.

Putting it together: `C k²h²/L² ≤ (2h² + 2hE)/L`, that is `C k² ≤ 4(N + h)(1 + E/h)`. ∎

**Limit.** Let `A_N` witness that `c > 0` is a quasi-Sidon constant: `k_N ~ c√N` and `|A_N + A_N| ~ C(k_N, 2)`. Then
`E_N = C(k_N+1, 2) − |A_N + A_N| = o(k_N²) = o(N)`. Take `h_N = ⌈√(N(E_N + 1))⌉`. Then `h_N/N → 0` and
`E_N/h_N ≤ √(E_N/N) → 0`. Dividing the lemma by `N` and letting `N → ∞` gives `C c² ≤ 4`. Every `C < C_1a`
is admissible, so `c² C_1a ≤ 4`.

**Numbers.** `C_1a ≥ 131/100` (Akhtyamov, Lean) gives `c ≤ 20/√131 = 1.747408…`. For comparison, the unverified
`C_1a ≥ 1.36028952297*` would give `c ≤ 1.71482`. The constant `1.768` in the Sully2490 README is the same
implication with Cloninger–Steinerberger's `C ≥ 1.28`.

**Credit.** Transfers between Sidon-type sets and autoconvolution constants are classical: Cilleruelo, Ruzsa and Vinuesa, "Generalized Sidon sets", Adv. Math. 225 (2010), 2786–2807 (arXiv:0909.5024), relate `B_2[g]` sets as `g → ∞` to constant 1a; see also Matolcsi–Vinuesa and others. The link to the autoconvolution constant (via a weak limit) is noted in the Sully2490/erdos-840 README,
and the bin-and-window idea goes back to Cloninger–Steinerberger (2017). What is ours: the finite smoothing argument
above, which needs no weak limits or measures, and the plug-in of the Lean-proved `C_1a ≥ 131/100`.

**Lean.** `Lab/Erdos840/Counting.lean` (fibre and pair-counting lemmas), `Tent.lean` (tents and the
"`h` integers per window" bound), `Finite.lean` (`finite_bound`, with `Admissible C` written exactly as the set in
`Constant1a.C1a`), `Bridge.lean` (the limit, with `h = ⌈εN⌉` for each `ε > 0` instead of a square root, then
`sq_mul_C1a_le` and `le_of_C1a_ge`). Statements use formal-conjectures' `Erdos840.IsQuasiSidonConstant` and
`Constant1a.C1a` unchanged; `C1a_eq` checks by `rfl` that `C1a` is the supremum of our admissible constants.
Standard axioms only. Akhtyamov's `C1a ≥ 131/100` is built on Lean v4.35.0-rc2 (we pin v4.33.1), so it enters
as the hypothesis `h131`; joining the two in one build (port either side) is still to do.

**Limit of the method.** The inequality `c² · C_1a ≤ 4` can never give better than `2/√C_1a`, and `C_1a ≤ 1.50266…`
(Tao's table, constant 1a), so this route stops at about `1.6315` however good the lower bounds on `C_1a` become.
Going further needs more than the supremum of `f∗f`, for example that the smoothed sum profile of a quasi-Sidon set is
flat (at most `2h²` almost everywhere). Observation from an external AI review (Gemini), checked by us.

## Log
- 2026-12-06: lower bound PARKED (project decision). External AI review (Gemini) of a kick-start brief: no new bound
  survived checking. Its "Tomar, C_1a ≥ 1.337" is not on Tao's constant-1a page and could not be found; two of its
  citations were wrong or untraceable. Useful: the method floor above, and a warning that small-N searches for
  stretched Erdős–Freud sets (`B ⊆ [1, αN]`, `α > 1/3`, collisions = solutions of `b1 + b2 + b3 − b4 = N`) overstate
  what works, because the lost fraction shrinks only like `δ³`. Open structural question left: can a dense Sidon set
  `B` have `(B+B) ∩ (N + B − B)` of size `o(N)`? A no would rule out that family.
- 2026-12-05 evening: lower-bound scouting, no construction found; see Dead ends.
- 2026-12-06: QS-1 Lean-checked (four files above), standard axioms; added to `Lab/Spec.lean` and the axiom audit.
- 2026-12-06: QS-1 hand proof written. Numerical check of the key inequality `max (g∗g) ≤ 2h² + 2hE` on an
  Erdős–Freud set (k = 50, E = 24) for h = 1, 3, 10, 40: holds, with equality at h ≤ 10. Next: Lean.
- 2026-12-05: problem picked by Kyle after the scouting round (no claims from us before this).

## Dead ends
- **Lower bound, unions of Sidon pieces (heuristic, 2026-12-05).** Write `A` as a union of pieces of full density
  (each piece a dense Sidon-type set `B_i` on an interval of length `ℓ_i`, so `|B_i| ≈ √ℓ_i`).
  (1) Two pieces with independent bases collide in `Θ(ℓ_i ℓ_j / max ℓ)` sums inside their cross family
  (`b + c = b' + c'`, i.e. `b − b' = c' − c`, has that many solutions), so comparable independent pieces cost `Θ(N)`. Only a reflected pair
  `B, T − B` has a collision-free cross family (`B + (T − B) = T + (B − B)`).
  (2) Families whose sum ranges overlap on a length `L` collide in `Θ(L)` sums unless arithmetic separates them.
  Residue-class separation (for example `B ⊆ 2ℤ`, `T` odd) costs more density than it gains (`c = 1`).
  (3) In the reflected-pair shape `A = B ∪ (T − B)` with separated sum ranges, `B` itself needs almost all
  *differences* distinct, and by Cilleruelo such sets have size `~ √M` (erdosproblems.com/840). That gives
  exactly `2/√3` at `M = N/3`.
  So beating Erdős–Freud needs a structure that is not a union of Sidon-type pieces. This matches Sullivan's finding
  that the Erdős–Freud set is locally rigid. These are heuristics, not theorems.
