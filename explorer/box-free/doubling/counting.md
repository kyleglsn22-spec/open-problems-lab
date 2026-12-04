# No affine-box-free 9-cube (so doubling gives at most 16)

**Theorem.** Let `f : [k]^3 → 𝔽₂` be affine on no box `{x₁,x₂}×{y₁,y₂}×{z₁,z₂}`. Then `⌊k²/4⌋ ≥ (k−4)(k−1)/2`.
In particular `k ≤ 9`, and for `k = 9` equality holds everywhere; the equality case is impossible too (section
"k = 9" below), so **`k ≤ 8`**. Status: paper proof, internal audit PASS (both parts). **Lean-proved**: `k ≥ 10` in `Lab/BoxFree/NoAffine10.lean`, `k = 9` in `Lab/BoxFree/NoAffine9.lean` (2026-12-04).

**Lemma 1 (affine boxes).** Write `R = {y₁,y₂}×{z₁,z₂}` and `f_x = f(x,·,·)|_R ∈ 𝔽₂⁴`. `f` is affine on
`{x₁,x₂}×R` iff `f_{x₁} + f_{x₂}` is constant on `R` and `f_{x₁}` has even weight.
*Proof.* An affine `a + b·i + c·j + d·l` has difference `b` (constant) and restriction `a + c·j + d·l` (even weight).
Conversely, the even-weight vectors on a 2×2 grid are exactly the 8 affine functions `a + c·j + d·l`; a constant
difference `b` then gives `a + b·i + c·j + d·l`. ∎

Call `f_x` *even* or *odd* by its weight, and let its *class* be `{f_x, f_x + 1111}` (4 even and 4 odd classes).
By Lemma 1, two layers `x₁ ≠ x₂` with the same even class give an affine box. So **for every `R`, at most 4 layers
`x` have `f_x` even**, and those have distinct classes. Hence at least `k − 4` layers are odd on `R`.

**Lemma 2 (odd rectangles in one layer).** For `h : [k]² → 𝔽₂`, the number of rectangles `R` on which `h` has odd
weight is at most `C(k,2)·⌊k²/4⌋`.
*Proof.* For rows `y₁ < y₂` let `d = h(y₁,·) + h(y₂,·)` with weight `w`. The rectangle on columns `z₁, z₂` is odd
iff `d(z₁) ≠ d(z₂)`, which happens for `w(k − w) ≤ ⌊k²/4⌋` column pairs. Sum over the `C(k,2)` row pairs. ∎

**Proof of the theorem.** Count pairs (layer `x`, rectangle `R`) with `f_x` odd. By Lemma 2 there are at most
`k·C(k,2)·⌊k²/4⌋`. By the bullet above there are at least `(k − 4)·C(k,2)²`. So
`k⌊k²/4⌋ ≥ (k − 4)·k(k − 1)/2`. ∎

| k | `⌊k²/4⌋` | `(k−4)(k−1)/2` | |
| --- | --- | --- | --- |
| 8 | 16 | 14 | slack (an 8-block exists, `f8.json`) |
| 9 | 20 | 20 | equality |
| 10 | 25 | 27 | **impossible** |

So the doubling lemma gives at most an 18-cube. Since affine-box-freeness is inherited by sub-cubes, `k ≥ 10` is
impossible for every `k ≥ 10` (the inequality also fails for all larger `k`).

**The k = 9 equality case.** Equality forces, for **every** axis playing the role of `x`:
1. in every layer, every two rows differ in exactly 4 or 5 places (`w(9 − w) = 20`), and likewise every two columns
   (count Lemma 2 by column pairs);
2. for every rectangle `R`, exactly 4 layers are even, and they show all 4 even classes once each.

`tight9b.py` adds these constraints to the SAT search (they are implied, so the search is still complete).

## k = 9 is impossible

**Theorem.** There is no affine-box-free `f : [9]^3 → 𝔽₂`. Hence the doubling lemma gives box-free cubes of side
at most 16, which `../cube16.txt` attains.

*Proof.* By consequence 1 above, a layer `h = f(x,·,·)` is a 9×9 binary matrix whose rows pairwise differ in 4 or
5 places. Let `M = ((−1)^{h(y,z)})`, a ±1 matrix. The inner product of rows `y, y'` is `9 − 2d(y,y') = ±1`; write it
`e_{yy'}`. Hamming distances satisfy `d(y,y'') ≡ d(y,y') + d(y',y'') (mod 2)`, so among any three rows the number
of distances equal to 5 is even, i.e. `e_{yy'}e_{y'y''}e_{yy''} = 1`. Then `e_{yy'} = s_y s_{y'}` with
`s_y = e_{0y}` (`s_0 = 1`). Multiplying row `y` of `M` by `s_y` gives a ±1 matrix `M'` with
`M'M'ᵀ = 8I + J` (`J` all ones). Its eigenvalues are 8 (8 times) and 17, so `det(M')² = 8⁸·17 = 2²⁴·17`, which is
not a perfect square, while `det M'` is an integer. Contradiction. ∎

(This is the equality case of Barba's determinant bound, which needs `2n − 1` to be a square; `2·9 − 1 = 17`.)
So the k = 9 SAT search is unnecessary; `tight9b.py` is kept only as a record.
