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
