# Doubling: box-free 2k-cubes from "affine-box-free" k-cubes

**Where it came from.** The box-free 14-cube found by helper chunk 8 (#574, PR #785; spec `n=14,q=14,shift=1,tflip=1,H=9`)
has a symmetry group of order 168, much more than the 42 the ansatz imposed. Besides the imposed `Z_14 ⋊ ⟨9⟩` it is
invariant, up to swapping colours, under the shift by 7 on any **single** axis:
`c(x+7, y, z) = 1 − c(x, y, z)` (and the same in `y` and `z`). So the 14-cube is a doubled 7-cube. That suggests the
construction below.

**Lemma (paper proof).** Let `f : [k]^3 → 𝔽₂` be such that on no box `{x₁,x₂} × {y₁,y₂} × {z₁,z₂}` (`x₁ ≠ x₂`,
`y₁ ≠ y₂`, `z₁ ≠ z₂`) is `f` affine, i.e. of the form `f(x_i, y_j, z_l) = a + b·i + c·j + d·l` for `i, j, l ∈ {0,1}`.
Put `h(x) = [x ≥ k]` and

  `c(x, y, z) = f(x mod k, y mod k, z mod k) + h(x) + h(y) + h(z)` on `[2k]^3`.

Then `c` has no monochromatic box.

*Proof.* Take a box in `[2k]^3`. If `x₁ ≡ x₂ (mod k)`, the two x-faces are complementary (`h` differs, `f` agrees),
so the box is not monochromatic; the same for `y` and `z`. Otherwise the residues are distinct in all three coordinates,
so they span a box of `[k]^3`. If the box were monochromatic with colour `b`, then
`f(x̄_i, ȳ_j, z̄_l) = b + h(x_i) + h(y_j) + h(z_l)` on it, which is affine. ∎

Formalised in Lean for every `k ≥ 1`: `Lab/BoxFree/Doubling.lean` (`double_boxFree`).

Monochromatic boxes are affine, so an affine-box-free `f` is also box-free. The condition is stronger: each box forbids
16 of the 256 patterns, not 2. But the search space is 8 times smaller, and SAT handles it easily.

## Results (CaDiCaL via `affine.py` / `affsym.py`)

| k | ansatz | vars | result | time |
| --- | --- | --- | --- | --- |
| 5, 6, 7 | none | k³ | SAT | ≤ 5 s |
| 7 | diagonal shift 1 | 49 | SAT | 0.0 s (re-finds a 14-cube) |
| 8 | none | 512 | SAT | 4 s |
| 8 | diagonal shift 2 (`Z_4`) | 128 | **SAT** | 0.1 s (`f8.json`, gives `../cube16.txt`) |
| 8 | diagonal shift 1, with or without colour flip | 64 | UNSAT | 5 s |
| 8 / 7 | with coordinate rotation | 22 / 17 | UNSAT | 0 s |
| 9 | diagonal shift 1 + rotation | 29 | UNSAT | 0 s |
| 9 | none; diagonal shift 1 or 3 | | running / timeout 100 s | |
| 10 | diagonal shift 1, with or without colour flip | 100 | UNSAT | 18 s |

So **a box-free 16-cube exists** (`../cube16.txt`, Lean `Lab/BoxFree/Cube16.lean`), and so does a 15-cube (restrict to
`[15]^3`). An affine-box-free 9-cube would give 18, and a 10-cube would give **20**, which is the Alm–Miller upper
bound (every 21-cube has a monochromatic box). The k = 9 and k = 10 searches are the helper chunks.

Usage: `python3 affine.py k` (plain); `python3 affsym.py k s tflip rot` (diagonal shift by `s` mod `k`,
`tflip = 1` swaps colours under the shift, `rot = 1` adds `(x,y,z) → (y,z,x)`).

## Helper chunks for k = 9 (an 18-cube): superseded

**No affine-box-free 9-cube exists** (`counting.md`), so these chunks are closed. The doubling lemma gives at most 16.


`affcc2.py` splits the k = 9 search into 165 cubes, using only symmetries that are exact:
adding a function of one coordinate keeps a function affine-box-free, so WLOG `f(x,0,0) = f(0,y,0) = f(0,0,z) = 0`;
permuting `z ∈ {1..8}` keeps that, so WLOG `f(1,1,z) = [z ≤ p]`; inside the two blocks of `z` we may still permute,
so WLOG `f(2,2,·)` is 1 on the first `a` of block 1 and the first `b` of block 2. Cube = `(p, a, b)`. Calibration:
cubes 0, 80, 150 each ran past 600 s, so a chunk is 2 cubes at 2400 s each (80 min). Chunk `j` = cubes `2j, 2j+1`,
`j = 0..82`.

    cd explorer/box-free/doubling
    python3 affcc2.py selftest
    python3 affcc2.py chunk --id J --log ../logs/k9-chunk-J.jsonl

A SAT line means an affine-box-free 9-cube: the doubled 18-cube is re-checked box by box and saved in the log.
All 165 cubes UNSAT would prove that doubling cannot give 18 (it says nothing about other 18-cubes).

## A formula for the 8-block (field symmetry)

`agl.py q mode` asks for an affine-box-free f that depends only on the orbit of `(x, y, z)` under the diagonal
affine maps `x → a·x + b` of the field F_q (`mode = full`, or `d` for multipliers of order `d`). Results (CaDiCaL):

| q | full AGL(1,q) | subgroups |
| --- | --- | --- |
| 3, 4, 8 | SAT (5, 6, 10 vars) | |
| 5 | UNSAT | translations only: SAT; with −1: UNSAT |
| 7 | UNSAT | multipliers of order 3: SAT (this is the 14-cube's symmetry); order 2 or 6: UNSAT |
| 9 | UNSAT | translations F_3^2 only: UNSAT (19 s); with −1, order 4, or Frobenius: UNSAT |

`enum8.py` lists all 12 AGL(1,8)-invariant solutions. On distinct triples every one is `Tr((y−x)/(z−x))` or its
complement (F_8 = F_2[a]/(a³+a+1)). So the 8-block is, up to these choices:

  f(x,y,z) = Tr((y − x)/(z − x)) for distinct x, y, z; f = 1 if y = z ≠ x; f = 0 otherwise.

`trace.py 3` checks it: 0 affine boxes out of 21,952. The same formula fails for q = 4 and q = 16 (q = 16 must
fail: it would give a 32-cube). The structured families give 3, 4, 7, 8 and stop there; the multiplier −1 is
fatal every time it is present (empirical within these families), and any multiplier group of even order
contains it. An affine-box-free 9-cube, if any, has none of the symmetries tested here; `affcc2.py` searches
without them.
