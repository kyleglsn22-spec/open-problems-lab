# Doubling on two axes: no cube of side 18 or more

Status: **paper proof, internal audit PASS** (review on PR 4208; written during the independent review of `papers/box-free-cubes/draft.md`,
2026-12-02). Small solver probes at the end are experiments, no claim.

`counting.md` (BF-6) shows that a cube doubled on all three axes has side at most 16. This note asks the same
question for a colouring doubled on only two axes, and finds that the same two lemmas answer it.

## Setup

A colouring `c` of `[2k] × [2k] × [m]` is **doubled on x and y** if

  `c(x + k, y, z) = 1 − c(x, y, z)`  and  `c(x, y + k, z) = 1 − c(x, y, z)`

for all `x, y < k` and all `z`. Equivalently `c(x,y,z) = g(x mod k, y mod k, z) + [x ≥ k] + [y ≥ k] (mod 2)` for a
**block** `g : [k] × [k] × [m] → 𝔽₂`. No condition is put on the z-direction. A cube doubled on all three axes is
the special case `m = 2k`, `g(x,y,z) = f(x,y,z mod k) + [z ≥ k]`.

A **window** is `W = {x₁,x₂} × {y₁,y₂}` with `x₁ ≠ x₂`, `y₁ ≠ y₂` in `[k]`; write `g_z|W ∈ 𝔽₂⁴` for the pattern of
level `z` on `W`, and call it *even* or *odd* by its weight.

**Lemma A.** `c` is box-free if and only if there are no window `W` and levels `z₁ ≠ z₂` with
`g_{z₁}|W = g_{z₂}|W` even.

*Proof.* Take a box of `c` with levels `z₁, z₂`. If its two x-values are congruent mod `k`, its x-faces are
complementary, so it is not monochromatic; the same for `y`. Otherwise the residues form a window `W`, and on level
`z` the box reads `g_z(x̄_i, ȳ_j) + a_i + b_j` where `a_i = [x_i ≥ k]`, `b_j = [y_j ≥ k]`. It is monochromatic of
colour `γ` iff `g_z(x̄_i, ȳ_j) = γ + a_i + b_j` on both levels, i.e. both levels show the same pattern, and that
pattern has the form `γ + a_i + b_j`. The patterns of this form on a 2 × 2 window are exactly the 8 even ones
(Lemma 1 of `counting.md`). Conversely, given `W` and two levels with the same even pattern `γ + a_i + b_j`, choose
the lifts of the residues with `[x_i ≥ k] = a_i`, `[y_j ≥ k] = b_j`; the resulting box is monochromatic. ∎

## The counting bound

**Theorem 1.** If a colouring of `[2k] × [2k] × [m]` doubled on x and y is box-free, then

  `C(k,2) · (m − 8) ≤ m · ⌊k²/4⌋`.

*Proof.* There are 8 even patterns, so by Lemma A at most 8 levels are even on any given window, and at least
`m − 8` are odd. Summing over the `C(k,2)²` windows, the number of pairs (level, window) with the level odd on the
window is at least `(m − 8)·C(k,2)²`. By Lemma 2 of `counting.md`, one level (a `k × k` matrix) is odd on at most
`C(k,2)·⌊k²/4⌋` windows, so the number of pairs is at most `m·C(k,2)·⌊k²/4⌋`. ∎

| base `2k × 2k` | `C(k,2)` | `⌊k²/4⌋` | bound on `m` |
| --- | --- | --- | --- |
| 16 × 16 (k = 8) | 28 | 16 | `m ≤ 18` (`12m ≤ 224`) |
| 18 × 18 (k = 9) | 36 | 20 | `m ≤ 18` (`16m ≤ 288`), equality at 18 |
| 20 × 20 (k = 10) | 45 | 25 | `m ≤ 18` (`20m ≤ 360`), equality at 18 |

## The equality case at k = 9

**Theorem 2.** A box-free colouring of `[18] × [18] × [m]` doubled on x and y has `m ≤ 17`.

*Proof.* By Theorem 1, `m ≤ 18`. Suppose `m = 18`. Then both counts in the proof of Theorem 1 are equal, so every
level is odd on exactly `C(9,2)·20` windows. In the proof of Lemma 2 this forces, for every level and every two rows
of it, `w(9 − w) = 20`, i.e. the two rows differ in exactly 4 or 5 places. This is consequence 1 of the equality case
in `counting.md`, and the determinant argument there ("k = 9 is impossible") applies to that single level verbatim:
after sign changes of rows the ±1 matrix `M'` of the level satisfies `M'M'ᵀ = 8I + J`, so `det(M')² = 2²⁴·17`, not a
square. Contradiction. ∎

**Corollary 3.** No box-free cube of side `n ≥ 18` is doubled on two axes. Since a doubled side is even, a box-free
cube doubled on two axes has side at most 16.

*Proof.* A side-`n` cube doubled on two axes has `n = 2k` with `k ≥ 9`. Restrict the block to 9 residues on each
doubled axis and to any 18 levels (`n ≥ 18`). The restriction is a block for `[18] × [18] × [18]`, and by Lemma A
box-freeness is inherited. This contradicts Theorem 2. ∎

BF-6 is the special case of a cube doubled on all three axes.

## Remarks

- **One axis.** If `c(x + k, y, z) = 1 − c(x, y, z)` only, with block `g : [k] × [n] × [n]`, the same analysis gives:
  `c` is box-free iff no rectangle of `[n]²` is monochromatic (in either colour) in two different layers `g(r,·,·)`.
  The count is `k·ρ(n,n) ≤ C(n,2)²`, which for `n = 2k` is the Alm–Miller layer bound `n·ρ(n,n) ≤ 2·C(n,2)²`
  (arXiv 2611.19635, Lemma 4.1). So one-axis doubling adds nothing to their bound, and stays open up to 20.
- **What is left open.** Theorem 2 allows a box-free `18 × 18 × 17` doubled on two axes (`36·9 = 324 ≤ 340`). Such a
  brick would contain a box-free 17-cube. The block has `9·9·17 = 1,377` unknowns.
- **Alm's conjecture** ("a box-free 2n-cube forces an affine-box-free n-block"). By Corollary 3 there is no
  two-axis-doubled box-free cube with `2n ≥ 18`, so two-axis doubling cannot produce a counterexample in that range.

## Probes (experiments, CaDiCaL 1.5.3 via PySAT, `two_axis.py k m cap [shift]`)

Every SAT answer is re-checked by brute force over all boxes of the doubled brick.

| k | m | extra condition | result |
| --- | --- | --- | --- |
| 9 | 3, 4 | none | SAT (< 1 s) |
| 9 | 5 | each level circulant (`g(x+1, y+1, z) = g(x, y, z)`) | SAT (0.2 s) |
| 9 | 5 | levels invariant under shift by 3 | SAT (25 s) |
| 9 | 6, 7, 8 | circulant levels | no answer in about 6 min each |
| 8 | 12 | none | no answer in 5 min, although solutions exist (restrict a three-axis 8-block) |

So the plain encoding stalls early even on instances known to be satisfiable; the stalls are not evidence about
existence. Separately: the block of `../cube16.txt` (16 levels) cannot gain a 17th level that keeps the two-axis
doubling (UNSAT at once; the same script re-finds a deleted level).
