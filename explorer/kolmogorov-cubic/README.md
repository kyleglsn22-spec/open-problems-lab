# Seven small limit cycles in a planar cubic Kolmogorov system

**Question.** A planar Kolmogorov system is a two-species population model
`x' = x P(x, y)`, `y' = y Q(x, y)` (the axes are invariant, so populations stay positive).
For `P`, `Q` quadratic (a *cubic* Kolmogorov system), how many small-amplitude limit cycles
can surround one positive equilibrium? Write `M_K(3)` for the maximum.

**Known.** `M_K(3) >= 6`: Lloyd, Pearson, Sáez and Szántó, *A cubic Kolmogorov system with six
limit cycles*, Comput. Math. Appl. 44 (2002) 445-455 (maximum weak-focus order 6 "for a specific
family"); a second 6-cycle example in Carvalho, da Cruz and Gouveia, arXiv 2304.05111 (2023),
which also gives `M_K(4) >= 13`, `M_K(5) >= 22`. We found no claim of 7 for the planar cubic case
(searches 2026-12-03; the 3-dimensional cubic case has 7, Gu–Zegeling–Huang 2023, a different problem).

**Claim KC-1 (ours, computer-assisted, interval arithmetic).** `M_K(3) >= 7`. There are cubic
Kolmogorov systems with a weak focus of order 7 at `(1, 1)` whose first six focus quantities are
independent functions of the parameters, so 7 small limit cycles bifurcate from `(1, 1)`.

## The family

With `u = x - 1`, `v = y - 1`:

    P = a1 u + a2 v + a3 u^2 + a4 u v + a5 v^2
    Q = b1 u - a1 v + b3 u^2 + b4 u v + b5 v^2,     b1 = -(1 + a1^2) / a2

so the Jacobian at `(1,1)` has trace 0 and determinant 1. This is every cubic Kolmogorov system
with a centre-focus at `(1,1)` and linear part of trace 0, up to a positive time rescaling
(8 parameters).

## Files

- `focus2.py`: focus quantities `L_1, L_2, ...` (complex-coordinate Lyapunov-function recursion,
  ring-generic: floats, mpmath, or arb balls with forward-mode derivatives).
- `realcheck.py`: an independent check in exact rational arithmetic (sympy, real-coordinate
  recursion). At point A it gives `L_1..L_6 ~ 1e-46` (the size of the 45-digit rounding) and
  `L_7 = -1.8998394...e-8`, agreeing with `focus2.py` in every printed digit (10) (`certs/realcheck_seed1.txt`).
- `climb.py`, `homotopy.py`: numerical search (least-norm Newton, then continuation in `L_k`
  from `L_k = c` to `0`, which keeps the path off the centre set).
- `move_fixed.py`: moves two parameters to chosen rationals along `L_1 = ... = L_6 = 0`.
- `cert.py`: the rigorous certificate (python-flint). Two parameters are fixed exactly; for the
  other six it runs a Krawczyk test on `(L_1, ..., L_6)` over a box of radius `1e-30`.
  Success proves (i) a unique exact zero in the box and (ii) an invertible `6 x 6` Jacobian of
  `(L_1..L_6)` on the box (the rank condition). It also checks that `L_7` has a fixed nonzero sign
  and `a2 != 0` on the box.

## Certificates

| Point | Fixed exactly | Unknowns in box (radius 1e-30) | `L_7` on box | Result |
| --- | --- | --- | --- | --- |
| A (`certs/order7_A.json`) | `a4 = -24/25`, `b5 = 27/25` | `a1, a2, a3, a5, b3, b4` | `-1.8654e-8` | certified |
| B (`certs/order7_B.json`) | `a1, a2` (the arb values stored in the file) | `a3, a4, a5, b3, b4, b5` | `+1.7479e-7` | certified |

Point A, box centres (60 digits): `a1 = -0.2935150205843467623471230212303239497427740762975096021043`,
`a2 = 3.066399646854855640083481245863708100720698951661252306132`,
`a3 = 0.3497485547430205955678169641114002720683856464963458108276`,
`a5 = 0.3308301393373103490075227681070084517745983049091998065246`,
`b3 = -0.3623212315392547487739250386590269162681728704567324870769`,
`b4 = 0.9148444936665639720010269013231990227501950958119800652466`.

Reproduce: `python3 cert.py certs/order7_A_start.json 7 30 800 "3=-24/25,7=27/25"` and
`python3 cert.py certs/order7_B_start.json 7 30 1000` (under a second each; needs `python-flint`,
`numpy`, `scipy`, and `../lv4-limit-cycles/cert4.py` for the dual-number class).

## Why order 7 plus rank 6 gives 7 cycles

Standard Hopf-Bautin argument. The statement we use (Christopher, *Estimating limit cycle
bifurcations from centers*, 2006; Roussarie, *Bifurcations of planar vector fields and Hilbert's
sixteenth problem*, Ch. 4; also Prop. 2.3/2.5 in arXiv 2304.05111): *if at a parameter value the
focus quantities satisfy `L_0 = L_1 = ... = L_{k-1} = 0` and `L_k != 0`, where `L_0` is the trace,
and the map from parameters to `(L_0, ..., L_{k-1})` has rank `k` there, then nearby parameters give
`k` hyperbolic limit cycles bifurcating from the focus.* Here `k = 7`; the trace enters only `L_0`,
so the rank is 1 + 6 = 7. At the certified point `L_1 = ... = L_6 = 0`,
`L_7 != 0`. Because the map from parameters to `(L_1, ..., L_6)` has rank 6 there, each `L_j` can be
moved independently. Make the signs alternate from `L_7` down to `L_1`, each change much smaller than the last.
Then add a trace term of the opposite sign to `L_1`. Each step creates one more small cycle around
`(1,1)`: 7 in total. All cycles stay near `(1,1)`, so inside the positive quadrant. The trace term is
available because the full cubic Kolmogorov family has a trace parameter (we normalised it to 0 above).

## Searches (2026-12-03)

`homotopy.py` seeds 1-100: 1 reached order 6, 3 reached order 7 (seeds 1, 34, 79; seed 18 also order 7 with
`L_7 ~ 2e-12`); seed 11 reached `L_1..L_6 = 0` on the centre set. Every attempt at order 8
(seeds 1, 79) fell onto the centre set (all further `L_k ~ 0`). The centre set has codimension 4,
so plain Newton for `k >= 4` often lands on it; continuation avoids that.

## Not claimed

- No upper bound. Order 8 was not reached; we do not know whether 8 cycles are possible.
- Novelty: as far as we know, no published planar cubic Kolmogorov system has 7 small cycles at one
  point. Checked 2026-12-03: Lloyd et al. 1996 studies the 4-parameter class
  `x' = x(x-2y+2)(Ax+y+B)`, `y' = y(2x-y-2)(Dx+y+C)` (at most 4 cycles). Lloyd et al. 2002 proves
  "at most six" for "a class of cubic Kolmogorov systems" with invariant lines (abstract, zbMATH; also
  described as factorizable `P`, `Q` by Liu–Sáez–Szántó 2003), so it does not cover the full family.
  Its full text is paywalled and we have not read it. The Western University thesis (Yun Tian 2014)
  has no planar Kolmogorov result.
