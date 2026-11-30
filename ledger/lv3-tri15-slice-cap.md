---
problem: Proved cap on small limit cycles for a 3-parameter family of predation loops (tri15)
parent: ledger/lv3-tri15-ceiling.md
result_id: LV3-C2 (proposed id; the food-web thread owns LV3 numbering)
lean_statement: none
status: proved (exact computer algebra + certified root isolation; one step uses 200-digit numerics, see Step 2); internal audit PASS for slices E and P (with this qualifier)
code: explorer/lv3-limit-cycles/exact_focus.py, slice_E.py, sliceE_l1.py, sliceE_cad.py, sliceE_zeros.py, sliceP_l1.py, sliceP_cad.py, sliceP_zeros.py
---

# Balanced predation loops: at most 1 small cycle

(Two families: equal self-limitation plus either equal conversion efficiency (slice E) or equal
predation pressure (slice P).)

## In plain terms

Pattern `tri15` is the rock-paper-scissors food web: 1 eats 2, 2 eats 3, 3 eats 1, every species
self-limited. We know 3 small limit cycles can occur (LV3-11) and conjecture 3 is the ceiling
(LV3-C1, not proved). This entry proves a ceiling for a natural 3-parameter family inside `tri15`:

> **all three species are equally self-limited, and every predator turns prey into growth with
> the same efficiency.** The three predation pressures are free.

In that family **every Hopf point is supercritical**, apart from the perfectly symmetric web.
When the coexistence equilibrium loses stability, exactly one small, stable cycle appears and
grows gradually. There is no hidden unstable cycle, no bistability between equilibrium and cycle,
and at most 1 small cycle. The perfectly symmetric web (all three predation pressures equal) is the
exception: it is a centre, with a continuum of neutral cycles.

Ecologically, matching efficiencies and self-limitation rule out the "sudden jump" route to
oscillation in the loop. In this family the equilibrium never collapses abruptly to a large cycle.

This is the first proved cap on cycle numbers for a web family that can actually oscillate. The
earlier ceiling, LV3-B1 (0 cycles), is for webs that can never cycle. It is a **local** result: it
counts the small cycles born at the equilibrium, not large cycles far from it.

## Setting

Equilibrium moved to (1,1,1); `x_i' = -x_i Σ_j A_ij (x_j - 1)`, growth rates = row sums. Slice E:

    A = [[ 1, -b,  s ],
         [ p,  1, -b ],
         [-b,  q,  1 ]],      b, p, q, s > 0,

so `b` is the common conversion efficiency and `p, q, s` are the predation pressures. With
`T = tr A`, `S` = sum of 2×2 principal minors, `D = det A`, the Jacobian `-A` has eigenvalues
`±iω, -T` exactly when `D = S T`, `S > 0`. Here `T = 3`, `S > 0` automatically, and the Hopf
condition is

    s (p q - 2b) = 8 + b^3 + 2b(p + q).

So the Hopf points of the family are `R = {b, p, q > 0, p q > 2b}`, with `s` solved from this
equation (it is positive exactly when `pq > 2b`). Every Hopf point of the family with these signs
appears in R exactly once. The family is invariant under the cyclic relabelling `(p, q, s) → (q, s, p)`.

## Theorem (LV3-C2)

Let `L1` be the first Lyapunov (focus) quantity at the Hopf equilibrium, with the sign
convention of `focus.py` (`r' = L1 r^3 + …` on the centre manifold).

1. `L1 ≤ 0` on R, and `L1 = 0` only on the symmetric line `p = q = s = 2 + b`.
2. On that line the equilibrium is a centre (equal growth rates; LV3-C1 mechanism (a), proved in
   `ledger/lv3-tri15-ceiling.md`).
3. Hence every other Hopf point of the family is a weak focus of order exactly 1 with `L1 < 0`.
   It is a supercritical Hopf point: a unique stable small cycle is born. **At most one limit cycle
   bifurcates from the equilibrium** under any small perturbation of all 12 Lotka–Volterra
   parameters, not only perturbations inside the family. This is the standard cyclicity of an
   order-1 weak focus, applied after reduction to the centre manifold.

Not covered: the cyclicity of the symmetric centres (perturbing a centre can give more cycles),
large-amplitude cycles, and webs outside this family.

## Proof

**Step 0: exact L1** (`sliceE_l1.py`, a few seconds). `exact_focus.py` runs the same normal-form
algorithm as `focus.py`. It uses exact arithmetic in `Q(b,p,q)(W)` with `W^2 = -S`, so no square
roots or rounding are involved. We scale `A` by `pq - 2b > 0`, which is a positive time change. Then

    numerator of L1 = -(1/2) · l1 · f0 · f3 · (pq - 2b)^3,

where `l1` is an irreducible polynomial of degree 11 with 157 terms (`sliceE_l1.txt`) and `f0`,
`f3` are explicit polynomials. All extra factors and all denominator factors are checked positive
on R. The check is exact: substitute `q = (2b + u)/p` and confirm every coefficient is positive.
A rational evaluation, compared with `focus.py` at 60 digits, fixes the sign: `L1 = -(positive) · l1`.
The proof is therefore about `l1`.

**Step 1: l1 never changes sign on R** (`sliceE_cad.py`, about 2 minutes). Fix `(b, p)` and let
`N(b, p)` be the number of real roots of `l1(b, p, ·)` with `q > 2b/p`. `N` can change only where:
a root crosses the wall `q = 2b/p`; a root escapes to infinity (the leading coefficient in `q`
vanishes); or two roots collide (`disc_q l1 = 0`). Exactly:

- `l1(b, p, 2b/p) = const · p b^2 (b^2+2p)^2 (bp+4)^3 E3`, and `E3 > 0` because its discriminant in
  `b` is `-p(12p^3 + 20p^2 - 13p + 8) < 0`;
- `lc_q(l1) = p b Q4` with `Q4 > 0`, checked by an exact case split on its discriminant;
- `disc_q(l1) = const · b^2 (b-p+2)^2 (b^2+2p)^2 (bp+4)^6 D48(b, p)`.

The only walls in the open quadrant are therefore `D48 = 0` and the line `p = 2 + b`. A cylindrical
decomposition gives 22 critical `b` values. These are the positive real roots of `disc_p D48`, of
the leading coefficient, and of `D48(b, 2+b)` and `D48(b, 0)`. Over the 23 open `b` intervals this
yields 102 open 2-cells. We count roots exactly at one rational sample point in each cell, using
certified FLINT root isolation. **`N = 0` in all 102 cells.** If `l1` were negative somewhere in R,
then near that point a whole open set of `(b, p)` would have a root above the wall: the leading
coefficient is positive, so `l1 → +∞` as `q → ∞`. That contradicts `N = 0` on a dense open set.
So `l1 ≥ 0` on R.

**Step 2: l1 vanishes only on the symmetric line** (`sliceE_zeros.py`, about 10 minutes). A zero of
`l1 ≥ 0` inside R is a local minimum, so all of `l1`, `∂_q l1`, `∂_p l1` and `∂_b l1` vanish there.

(a) On the line `p = 2 + b`, `l1 = (q - 2 - b)^2 · M(b, q)`. Every coefficient of `M` is positive
except `-32 b^2 q^3`. Grouping that term with its neighbours gives
`16 b^3 q^3 - 32 b^2 q^3 + 32 b q^3 = 16 b q^3 ((b-1)^2 + 1) > 0`. So the only zero on the line is
`q = 2 + b`, the symmetric web.

(b) Off the line, `(b, p)` is a common zero of three polynomials: `D48`; `R54`, the essential factor
of `Res_q(l1, ∂_p l1)`; and `R55`, the essential factor of `Res_q(l1, ∂_b l1)`. Both gcds with
`D48` are 1. So `b` is a root of `gcd(Res_p(D48, R54), Res_p(D48, R55))`, which leaves 4 positive
candidates (`b ≈ 0.9407, 1.3953, 2, 2.6823`). At each candidate `b*`, take each positive root `p*`
of `D48(b*, ·)` and list all roots of `l1(b*, p*, ·)`, at 200 digits. Every real double root lies
below the wall `q = 2b*/p*` or is negative, by margins of 2.2 or more. So none lies in R.

*Rigor note.* Steps 0, 1 and 2(a), and the candidate set in 2(b), are exact or use certified ball
arithmetic. The final location check in 2(b) uses 200-digit floating point (mpmath polyroots) with
large margins, and is not yet a ball-arithmetic certificate. Upgrading it, e.g. by Krawczyk on the
system `l1 = ∂_q l1 = 0` at each candidate, is a small follow-up. ∎


## Second family: equal predation pressure (slice P), also proved

    A = [[ 1, -u,  c ],
         [ c,  1, -v ],
         [-w,  c,  1 ]],      u, v, w, c > 0,

so all three predators remove prey at the same per-capita rate `c`, and the conversion efficiencies
`u, v, w` are free. The Hopf condition is `w (uv + 2c) = c^3 - 2c(u + v) - 8`, so the Hopf points
are `RP = {c, v > 0, 0 < u < U(c,v)}` with `U = (c^3 - 8 - 2cv)/(2c)`.

**Theorem (part of LV3-C2).** `L1 ≤ 0` on RP, and `L1 = 0` only on the symmetric line
`u = v = w = c - 2`. That line is again a circulant matrix (equal growth rates), so it is a centre.
Every other Hopf point is supercritical, and at most 1 small cycle is born.

**Proof.** Same three steps.
- `sliceP_l1.py`: `L1 = -(positive on RP) · l1P`. The polynomial `l1P` is slice E's in disguise:
  `l1P(c, v, u) = -l1E(-c, -v, -u)`. This is checked exactly, but the region is different, so the
  sign proof has to be redone.
- `sliceP_cad.py`: a decomposition of the `(c, v)` base with respect to the discriminant, the
  leading coefficient, `l1P` at both fibre ends `u = 0` and `u = U`, and the boundary
  `c^3 = 8 + 2cv`. Every open base cell has no root in the fibre `(0, U)`, and `l1P > 0` at the
  fibre midpoint.
- `sliceP_zeros.py`: zeros are local minima. On the line `v = c - 2` the only zero is the symmetric
  web; this is a one-level exact check. Off the line, the candidates are the negative roots `b* = -c`
  of the same gcd as in slice E. Each is checked at 200 digits; none lands in RP.

The same rigor note as for slice E applies to the last check. The zeros step also uses that the dropped factor `b^2 + 2p = c^2 - 2v` is nonzero on RP; it is, since `c^2 - 2v > 8/c` there (from `U > 0`).

## Evidence beyond the proof

- 92,401 random points of R (log-uniform over 10^±3): `l1 > 0` at every one.
- Equal self-limitation alone, with all six off-diagonal strengths free, gives both signs of `L1`.
  So the cap of 1 really depends on the second symmetry, and the cap for full `tri15` stays the open
  conjecture LV3-C1 (≤ 3).
- Exact `L2` and `L3` on slice E were also computed (`slice_E.py 3`, about 40 minutes). They are not
  needed here, since `L1` already decides every point.

## Reproduce

    cd explorer/lv3-limit-cycles
    python3 sliceE_l1.py      # step 0, writes sliceE_l1.txt
    python3 sliceE_cad.py     # step 1
    python3 sliceE_zeros.py   # step 2
    python3 sliceP_l1.py && python3 sliceP_cad.py && python3 sliceP_zeros.py   # slice P

Requires `python-flint` 0.9 and `mpmath`.
