# BF-10: no box-free 20-cube has every slot matrix with at least 95 ones

Status: **hand proof plus a short exact computation; three independent implementations agree (seat, critic,
write-up). Internal audit PASS (PR #4593); the auditor also re-derived the enumerations with its own code.** Found in the second idea tournament (`../tournament/`, item Y9, seat B),
re-derived by the tournament critic (`../tournament/critic-work/t95.py`), and re-derived a third time for this
note with new code (`t95_check.py`, `piece_check.py`).

## In plain words

A box-free 20-cube would need almost every "slot matrix" (the pattern of cells where two parallel slices agree
on a colour) to be close to the best possible size, 96. BF-9 says the slot matrices with 95 or 96 ones are all
pieces of one geometric object, the projective plane of order 4. This note shows that a cube cannot be built
*only* out of such pieces: if every one of its 1,140 slot matrices had 95 or 96 ones, three counts that tie the
three directions together would contradict each other. So any box-free 20-cube, if one exists, must contain at
least one slot matrix with 94 ones or fewer, i.e. a piece outside BF-9's list.

It is a statement about whole cubes. It does not bound a single stack of three slices, so it does not by itself
close Case II of the triple route (`../upper/README.md`), and it says nothing once some slot has 94 ones or fewer.

## Statement

**Theorem (BF-10).** Let `c : [20]³ → {0,1}` be box-free. Then some slot matrix of `c` (in some direction) has at
most 94 ones.

## Notation

Directions `b ∈ {x, y, z}`. A **line** in direction `b` is a set of 20 cells with the other two coordinates fixed;
`r` is its number of ones and `ρ = r − 10`. `E_b = Σ ρ²` over the 400 lines in direction `b`.

For two values `i < j` of coordinate `b` and a colour `γ`, the **slot** `S_b(i, j, γ)` is the 20 × 20 0/1 matrix,
indexed by the other two coordinates, with a 1 where both cells (at `b = i` and `b = j`) have colour `γ`. The cube
is box-free iff every slot is C4-free, so every slot has at most `z(20) = 96` ones. `D_b = Σ (96 − |S|)` over the
380 slots of direction `b`.

For a slot `S` and one of its rows or columns, the **deficiency** is `e = 5 − (number of ones on it)`.

## Ingredients

**(A) Line count.** A line with `r` ones puts `C(r, 2) + C(20 − r, 2) = 90 + ρ²` ones into the slots of its
direction. Summing over the 400 lines of direction `b`: `Σ |S| = 36000 + E_b`, i.e.

  `D_b + E_b = 480` for each direction `b`.

**(B) Slot facts (BF-9, and `piece_check.py`).** Assume every slot has at least 95 ones ("H95"). By BF-9 every
slot is `PG(2,4)` minus a flag (96), minus an anti-flag (95), or minus a flag and one more incidence (95). On these
pieces every row and column deficiency is 0, 1 or 2. A deficiency 2 (call it a **special**) occurs only in the
third type, and there at most once per slot (one row or one column). `piece_check.py` builds `PG(2,4)` from
scratch and checks this on all 5 + 16 + 480 pieces through a fixed point.

Consequences of H95: `D_b` = number of 95-slots of direction `b`, so `E_b = 480 − D_b = 100 + (number of 96-slots
of direction b) ≥ 100`. The number of specials in the whole cube is at most the number of 95-slots,
`Σ_b D_b = 1440 − (E_x + E_y + E_z)`.

**(C) Slice identities (exact, for every 0/1 matrix).** Take a slice `M`, say `x = x₀`, as a 20 × 20 matrix with
rows `y` and columns `z`. Column `z` of `M` is a line in direction `y`, row `y` is a line in direction `z`. Write
`ρ_i` for the column values, `ρ'_y` for the row values, `s = Σ ρ_i²`, `s' = Σ ρ'_y²`, and `δ = Σ ρ_i = Σ ρ'_y`
(the weight of the slice minus 200).

For two columns `i < j` and a colour `γ`, the number of rows `y` with `M[y][i] = M[y][j] = γ` is the number of ones
of row `x₀` in the slot `S_z(i, j, γ)`. So `e_γ(i, j) = 5 − #{y : M[y][i] = M[y][j] = γ}` is that row's deficiency.
Put `u = e_1 + e_0` and `t = ρ_i + ρ_j`. Then:

- (I1) `Σ_{i<j} u = 100 − s'`, because `Σ_{i<j} (#11 + #00) = Σ_y (90 + ρ'_y²)`.
- (I2) `e_1 − e_0 = −t`, because `#11 − #00 = (column sum i) + (column sum j) − 20`.
- (I3) `Σ_{i<j} u² = Σ_{y<y'} u'²`, where `u'` is the same quantity for row pairs. With `B = 2M − J` (±1 entries),
  `(BᵀB)_{ij} = −2u` for `i ≠ j`, so both sides equal `(tr (BᵀB)² − 8000)/8` and `tr (BᵀB)² = tr (BBᵀ)²`.

Row pairs `y < y'` give in the same way the deficiencies of row `x₀` in the slots `S_y(y, y', γ)`, with the roles
of `s` and `s'` swapped in (I1).

Every row or column of every slot is seen by exactly one slice in this way (a row of `S_z(i,j,γ)` indexed by `x₀` is
seen by the slice `x = x₀`; a column indexed by `y₀` by the slice `y = y₀`). So, summed over all 60 slices, the
specials seen are at most the specials of the cube, and `Σ (s + s') = 2(E_x + E_y + E_z)` (each line lies in two
slices).

## Proof

Assume H95.

**Step 1 (slice sides).** Every `e` is 0, 1 or 2, so `|t| = |e_1 − e_0| ≤ 2` for every column pair: the 20 column
values of a slice have all pairwise sums in `[−2, 2]`, so each value is between −3 and 3. Same for rows.
`t95_check.py` lists all such multisets of 20 values: 274.

**Step 2 (what a pair costs).** Given `t`, the possible `(e_1, e_0)` are:

| `t` | `u` | specials in the pair |
| --- | --- | --- |
| 0 | 0, 2, 4 | 0, 0, 2 |
| ±1 | 1, 3 | 0, 1 |
| ±2 | 2 | 1 |

So for a side with `n₀`, `n₁`, `n₂` pairs at `|t| = 0, 1, 2`, if `a` and `b` pairs with `t = 0` have `u = 2` and
`u = 4`, and `c` pairs with `|t| = 1` have `u = 3`, then `Σ u = 2a + 4b + n₁ + 2c + 2n₂`,
`Σ u² = 4a + 16b + n₁ + 8c + 4n₂`, and the side holds `2b + c + n₂` specials.

**Step 3 (cheapest slice).** For each pair of sides (columns, rows) with the same `δ`, `t95_check.py` minimises the
number of specials over all `(a, b, c)` on both sides subject to (I1) on each side and (I3) across them. Over all
feasible slices, with `E = s + s'`:

- `δ` even: specials `≥ 8E − 60` (equality e.g. at `E = 8` with 4 specials);
- `δ` odd: specials `≥ 8E − 74` (equality at `E = 14` with 38 specials).

This step only uses necessary conditions, so it is a valid lower bound whether or not each slice type occurs.

**Step 4 (supply against demand).** Let `ΣE = E_x + E_y + E_z` and `K` the number of slices with odd weight.
Summing Step 3 over the 60 slices, `Σ specials ≥ 8 · 2ΣE − 60·(60 − K) − 74K = 16ΣE − 3600 − 14K`. By (B) it is
at most `1440 − ΣE`. So `17 ΣE ≤ 5040 + 14K`.

**Step 5 (slice weights).** For two slices `x₀ ≠ x₁` of the same direction, the colour-1 and colour-0 slots between
them differ in size by `(w₀ − 200) + (w₁ − 200) = δ₀ + δ₁`. Both sizes are 95 or 96, so `|δ₀ + δ₁| ≤ 1`. With 20
slices per direction this forces every `δ ∈ {−1, 0, 1}`, with at most one `+1` and one `−1` per direction, so
`K ≤ 6`, at most 2 per direction. A slice with `δ = ±1` and a partner with `δ = 0` give slots of sizes 96 and 95,
so each odd slice brings at least 18 slots of size 96 in its direction, all distinct. By (B),
`E_b = 100 + (96-slots of direction b) ≥ 100 + 18·K_b`, so `ΣE ≥ 300 + 18K`.

**Step 6.** `17(300 + 18K) = 5100 + 306K > 5040 + 14K` for every `K ≥ 0`. Contradiction. ∎

The margin is thin: at `K = 0` the bound is `ΣE ≤ 296.47` against `ΣE ≥ 300`, about one special per slice.

## Checks

| check | what it does | result |
| --- | --- | --- |
| `piece_check.py` | own `PG(2,4)`; deficiencies of all 95/96 pieces through a fixed point | `e ∈ {0,1,2}`, ≤ 1 special, none in 96 and anti-flag pieces (`piece_check.log`) |
| `t95_check.py` | own enumeration of sides and slice types (exact integers), Steps 3–6 | even min −60, odd min −74; contradiction for `K = 0..6` (`t95_check.log`) |
| `../tournament/critic-work/t95.py` | critic's independent version (rationals, small integer programs) | same minima, same conclusion |
| `../tournament/seat-scripts/b/slicetypes.py` | the seat's original | same minima |

The three programs count "slice types" differently (seat and critic: 68, this note: 94 ordered / 62 unordered,
because it does not prune sides by `Σ|t| ≤ 100` in advance and counts ordered pairs). Only the two minima enter the
proof, and all three agree on them.

## What is left for cap 19

Any box-free 20-cube has a slot with at most 94 ones. BF-11 (`../stability/BF94.md`) classifies 94-one slots, but
94-slots allow deficiencies 3 and two specials per slot, and the bound `E_b ≥ 100` disappears, so the argument
above does not extend as it stands: a cube whose lines all have 10 ones passes every per-slice count used here.
