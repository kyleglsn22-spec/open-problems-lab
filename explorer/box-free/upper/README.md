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

## Structure of a near-extremal triple (k = 20)

Write the three slices as 0/1 matrices `A_i, A_j, A_l` on the 20 × 20 grid. The colour-1 slot of `(i,j)` is the
entrywise product `A_i∘A_j`, the colour-0 slot is `Ā_i∘Ā_j`. Disagreement sets satisfy `D_ij ⊕ D_jl = D_il`, so every
cell lies in 0 or 2 of them and `N = 400 − (|D_ij| + |D_il| + |D_jl|)/2`.

If all six slots have 96 ones (`N = 88`), then `|A_i ⊕ A_j| = 208` and `|A_i∘A_j| = (w_i + w_j − 208)/2 = 96`, so
`w_i + w_j = 400` for each pair and every slice has exactly 200 ones (at k = 21 the analogous sums are odd, which
is the parity contradiction). The three colour-1 slots `E_ij = A_i∘A_j` are extremal C4-free configurations that
pairwise intersect exactly in `T = A_i∘A_j∘A_l` (`|T| = N₁`), the colour-0 slots likewise in `T'` (`|T'| = N₀`),
`N₀ + N₁ = 88`, and the two unions (sizes `288 − 2N₁` and `288 − 2N₀`) partition the grid.

So the `S₃(20) ≤ 568` target asks: can six extremal or near-extremal C4-free 20 × 20 configurations be arranged
like this? (Since `S₃ = 400 + 2N` is even, `S₃ ≥ 569` means `S₃ ≥ 570`, i.e. a total deficit of at most 6 below
`6·96`.) Local search (`sa3.c`, simulated annealing on 20 × 20 × 3 box-free arrays)
only reaches `N ≈ 48`, far below 85, but it also never gets near the Zarankiewicz number, so this is no evidence.
Row-sum (Cauchy–Schwarz) relaxations give `N ≤ 91`, weaker than the 88 from `z(20) = 96`, so any proof has to use
the global structure of near-extremal configurations.

## Update: the extremal pieces are unique; small analogues; solver limits

**The perfect 20 × 20 piece is unique.** Damásdi, Héger and Szőnyi ("The Zarankiewicz problem, cages, and
geometries", Cor. 3.19 (3.3) with `n = 4`, `c = 4`) show `Z₂,₂(20, 20) ≤ 96` and that every configuration reaching
96 embeds in a projective plane of order 4. Since `PG(2,4)` is the only plane of order 4, every extremal slot is
`PG(2,4)` minus a point and a line through it (an incident point-line pair, a "flag"), up to permuting rows and
columns. The same holds at `q²+q` for `q = 2, 3` (sizes 6 and 12). Two such copies *can* be disjoint on the same
20 × 20 grid (found by hill-climbing), so the pair level alone gives nothing.

**Small analogue, `q = 2` (k = 6).** The six slots of three slices can hold at most 92 ones, 4 short of the
trivial `6·16 = 96`: `trilex.py 6 28` is SAT, `trilex.py 6 29` and `6 30` are UNSAT (seconds, with double-lex
symmetry breaking). Maximal triples come with several slot-size profiles, e.g. (16,16,16,15,15,14) and
(16,16,16,16,16,12). So at `q = 2`, three slices can't all be perfect.

**Solver limits.** `tri_pg.py T` fixes one slot to the unique extremal piece (valid whenever some slot is extremal,
e.g. for `N ≥ 86` at k = 20) and, with `--strong`, adds the implied plane structure (exact slot sizes, row and
column degrees `q, q+1`, two non-deficient lines share exactly one mark). Runs at k = 20 (`T = 80, 86, 88`, CaDiCaL,
MapleChrono, Glucose, Lingeling, up to 2 h each) and at k = 12 (`Q=3 tri_pg.py 63 --strong`, and plain
`trilex.py 12 61/63`, 2 h each) did not finish. Simulated annealing with one slot fixed reaches only `N ≈ 54` at
k = 20 (need 85 to matter).

**What this means.** Even ruling out three perfect slices at k = 20 would give only `S₃(20) ≤ 574`; a cap of 19 via
triples needs `≤ 568`, i.e. every triple at least 8 short. That needs the structure of 20 × 20 C4-free
configurations with 90–95 ones, which are not covered by the embedding theorem above. Off-the-shelf SAT does not
reach this; a custom search built on `PG(2,4)` or a new counting idea would be needed.

## Update 2026-12-02: one-day probe of the cap-19 route (negative, no claim)

Goal: decide whether `S₃(20) ≤ 568` (equivalently `N ≤ 84` constant cells on any box-free 20 × 20 × 3 stack) is
within reach. Verdict: **not with the tools we have**; neither direction moves even at the small analogue k = 12.

**Two cases (reduction R1, unaudited).** `S₃ ≥ 570` means the six slot deficits `96 − |slot|` sum to at most 6, so
either (I) some slot has 96 ones and is therefore `PG(2,4)` minus a flag (unique), or (II) all six slots have exactly
95 ones. The literature classifies only the 96 case (Damásdi–Héger–Szőnyi); nothing is published on 90–95-one
C4-free 20 × 20 matrices. J. Tan, "An attack on Zarankiewicz's problem through SAT solving" (arXiv 2203.02283), lists
all *maximal* matrices up to about z = 100, and his partition method is the natural tool for a 95-list. Two more
observations (unaudited): the colour-1 slots form a sunflower (pairwise intersections all equal the all-1 cells), and
the same holds for colour 0; per-row bookkeeping forces the constant cells to spread almost evenly over rows and
columns if all slot degrees are at most 5.

**Runs (all inconclusive).**
- `tri_pg_min.py T` (Case I: `tri_pg.py` plus "every other slot ≥ MINSLOT"): k = 20, T = 85, CaDiCaL and
  MapleChrono, 1 h each: no answer. Analogue k = 12 (`Q=3 MINSLOT=41`, T = 61): 1 h, no answer; split on the third
  slice's values at 8 cells of the fixed slot, every one of the first cubes exhausts 200k conflicts.
  At k = 6 (`Q=2`) it gives T = 28 SAT, 29 UNSAT instantly (matches `trilex.py`).
- `tri_all95.py 20 95` (Case II, all six slots exactly 95): 1 h, no answer. At k = 6 the analogue (all 15) is SAT.
- Lower bounds at k = 12 (trivial maximum N = 63; the analogue of "8 short" is 59): annealing (`sa3.c` with k = 12)
  reaches 47; the sunflower construction `sunflower.py` (colour-1 slots = G, sG, s²G for a 3-cycle s on three
  concurrent lines; colour-0 side by SAT) reaches **N = 51**, and T ≥ 54 times out at 5 min. At k = 20 the same
  construction's colour-0 side does not solve in 10 min.

**What it would take.** (1) A classification of C4-free 20 × 20 matrices with 90–95 ones (Tan-style), or at least of
the 95-one ones for Case II; (2) a custom search for Case I that uses the 1152-element flag stabiliser. Even then the
route may simply be false: at k = 6 the best triple is only 2 constant cells short of trivial (N = 28 of 30), and
k = 20 needs 4 short (84 of 88). The k = 12 truth (between 51 and 63; 59 is the threshold analogue) would be the
decisive calibration point.

## Update 2026-12-04: two partial results from the idea tournament

- **BF-11** (`../stability/BF94.md`): every C4-free 20 × 20 matrix with ≥ 94 ones embeds in `PG(2,4)`; sharp at 93.
  For `S₃ ≥ 570`, every slot with deficit ≤ 2 is now a known plane piece; the profiles with a slot at deficit ≥ 3
  are listed there (each has at most two unclassified slots and at least two slots at 96).
- **BF-10** (`../cube95/README.md`): no box-free 20-cube has all its slots at 95 or 96. This is a whole-cube
  statement and does not bound a single triple, so the target `N ≤ 84` for every stack is still open. The best
  known stack has `N = 80` (`../tournament/`, check85: exactly 80 in the derived-plane class with 16 commonly full rows).

**The sub-problem in one line.** `N₃(20)` = largest number of all-agree cells in a box-free 20 × 20 × 3 stack.
Known: `80 ≤ N₃(20) ≤ 88` (lower: the tournament's explicit stack; upper: trivial, from six slots of at most 96).
`N₃(20) ≤ 84` would give cap 19.
