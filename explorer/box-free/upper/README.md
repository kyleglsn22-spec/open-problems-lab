# Upper bound 20: the Zarankiewicz picture, and what a cap of 19 would need (notes)

Status: notes and a reduction, no new bound. The 21 argument below is a re-derivation of Alm–Miller's cap
(arXiv 2611.19635, Thm 7.4) in a slightly different count.

## The slot matrices

Let `c : [k]^3 → {0,1}`. Fix two z-values `i < j` and a colour `γ`. The **slot matrix** `S(i,j,γ)` is the `k × k`
0/1 matrix (rows = layers `x`, columns = rows `y`) with a 1 where `c(x,y,i) = c(x,y,j) = γ`. A monochromatic box
`{x₁,x₂}×{y₁,y₂}×{i,j}` is exactly a 2×2 all-ones submatrix of some `S(i,j,γ)`. So **`c` is box-free iff every slot
matrix is C4-free**, and then `|S(i,j,γ)| ≤ z(k)`, the Zarankiewicz number `z(k,k;2,2)`.

Counting all 1s of all `2·C(k,2)` slot matrices line by line: a line `(x,y,·)` with `r` ones contributes
`C(r,2) + C(k−r,2) ≥ q(k)` (minimum at `r = ⌊k/2⌋`). So a box-free k-cube needs

  `k² · q(k) ≤ 2·C(k,2)·z(k)`.

| k | needed `k²q(k)` | allowed `2C(k,2)z(k)` | z(k) | |
| --- | --- | --- | --- | --- |
| 19 | 29,241 | 30,096 | 88 | 2.8 % slack |
| 20 | 36,000 | 36,480 | 96 | 1.3 % slack |
| 21 | 44,100 | 44,100 | 105 | equality |

(`z(k)` values from the standard table, Guy / Afzaly–McKay; the elementary bound `z(n) ≤ n(1+√(4n−3))/2` gives
`z(20) ≤ 97`, which leaves the conclusions below unchanged.)

**k = 21.** Equality forces every slot matrix to be C4-free with 105 = z(21) ones, i.e. the incidence matrix of the
projective plane of order 4, and every line to have 10 or 11 ones. Then each pair of z-values agrees in 210 cells
and disagrees in 231, so if `w_i` is the number of 1s in the slice `z = i`, `w_i + w_j = (2·105) + 231 = 441` for
all `i ≠ j`; three slices give `2(w_i + w_j + w_l) = 1323`, which is odd. So no box-free 21-cube (Alm–Miller's
parity step, in this language). **The cap is 20 because 21 is exactly where every pair of slices would have to be a
projective plane of order 4.**

## What a cap of 19 needs (triple reduction)

Every slot `(i,j,γ)` lies in exactly `k − 2` triples `{i,j,l}`. Let `S₃(k)` be the largest possible total size of
the six slot matrices of three slices (each C4-free). Then a box-free k-cube needs

  `k²·q(k) ≤ Σ slots ≤ C(k,3)·S₃(k)/(k−2)`.

For k = 20 the right side is `63.33·S₃(20)`, so **`S₃(20) ≤ 568` would rule out a box-free 20-cube** (the trivial
bound is `6·96 = 576`). For three slices, the total equals `400 + 2N` where `N` is the number of cells on which all
three slices agree, so the target is `N ≤ 84` (trivially `N ≤ 88`). In words: three near-extremal Zarankiewicz
configurations that share a common core cannot all be near-extremal. Equality in the trivial bound would need all six slot
matrices to have 96 ones (extremal C4-free configurations, e.g. `PG(2,4)` minus an incident point-line pair; we have
not checked whether that is the only one), with the three colour-0 matrices pairwise meeting exactly in the
all-0 cells (`N₀` of them) and the colour-1 matrices in the all-1 cells, `N₀ + N₁ = 88`.

`tri.py k T` asks a SAT solver whether `N ≥ T` is possible; plain CDCL does not finish even for `T = 60` within
2 minutes, so a proof will need the classification of near-extremal C4-free 20 × 20 matrices (Afzaly–McKay style)
plus a structured search, or a further counting idea. Open.
