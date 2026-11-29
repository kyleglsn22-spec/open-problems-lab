---
problem: Balanced 3-species Lotka–Volterra webs (patterns tri01, tri09) have no periodic orbits
parent: ledger/lv3-limit-cycles.md
result_id: LV3-B1
lean_statement: none yet
status: internal audit PASS after hypothesis fix (A_jj >= 0 added to (S))
numerics: explorer/lv3-limit-cycles/balanced_check.py
---

# LV3-B1: mutualist triangles never cycle

## In one paragraph (ecology)

Take three species where every pair helps each other (three mutualists, pattern `tri09`), or where two mutualists
both compete with a third species (pattern `tri01`; this is the same thing after we count the third species "the
other way round"). Suppose each species limits itself (crowding within the species). Then the community **cannot
oscillate at all**: there is no boom–bust cycle of any size, for **any** growth rates, including obligate
mutualists that would die out alone. Every trajectory either settles toward an equilibrium, or a species is lost,
or the populations run away together. So for these two patterns the maximum number of limit cycles is exactly
**0**. This is the first proved *upper* bound in the 16-pattern module map; every other entry is a lower bound.

## Statement

**Theorem LV3-B1.** Consider

    x_i' = x_i ( r_i − Σ_j A_ij x_j ),   i = 1, 2, 3,

on the open positive orthant, with arbitrary real `r_i` (the lab's normalised form `x' = −x∘A(x−1)` is the case
`r = A·1`). Assume

- **(B) balanced signs:** there is a sign vector `s ∈ {±1}^3` with `s_i s_j A_ij ≤ 0` for all `i ≠ j`
  (with `s = (1,1,1)` this says all off-diagonal interactions are mutualistic or absent);
- **(S) self-limitation:** `A_jj ≥ 0` for every `j` (no species promotes its own growth), and for each `i` there is
  some `j ≠ i` with `A_jj − s_i s_j A_ij > 0`. Both hold whenever all `A_jj > 0` (every species self-limited).
  (The termwise condition `A_jj ≥ 0` is needed: with a self-promoting species the curl in Step 6 can change sign.
  Example from the audit: `s = (1,1,1)`, `A = [[−3,−.1,−.1],[−.1,1,−.1],[−.1,−.1,1]]`, curl `(0.022, −29.0, −29.0)` at
  `x = (10, .01, .01)`.)

Then the system has **no nonconstant periodic orbit** in the open orthant.

No assumption is made on the growth rates, on boundedness, on the M-matrix property, or on the existence or
uniqueness of an interior equilibrium.

In the lab's `patterns.py` convention, `tri09` (all mutualists) is balanced with `s = (1,1,1)` and `tri01` (1, 2
mutualists, both compete with 3) is balanced with `s = (1,1,−1)`. These are the only two balanced triangle patterns.
For all 16 patterns, the explorer sets every diagonal entry `A_ii = 1 > 0`, so (S) holds.

## Proof

Notation: `≤` is the componentwise order on R³, `K = {v : v ≥ 0}`, `e = (1,1,1)`.

**Step 0: coordinates.** Put `w_i = s_i log x_i`. This is a diffeomorphism from the open orthant onto R³, so
periodic orbits correspond. The system becomes `w' = g(w)` with

    g_i(w) = s_i ( r_i − Σ_j A_ij x_j ),   x_j = exp(s_j w_j),
    ∂g_i/∂w_j = − s_i s_j A_ij x_j.

By (B) every off-diagonal entry of `Dg` is `≥ 0`: the field `g` is **cooperative** on the convex set R³. Its
diagonal entries are `∂g_j/∂w_j = −A_jj x_j`.

Suppose, for contradiction, that `Γ` is a nonconstant periodic orbit of `g`, of minimal period `T > 0`.

**Step 1: no two points of Γ are ordered.** Kamke's theorem: for a C¹ cooperative field on a convex open set,
`a ≤ b` implies `φ_t(a) ≤ φ_t(b)` for all `t ≥ 0` at which both are defined (Smith 1995, Prop. 3.1.1). Both are
defined for all t when `a, b ∈ Γ`. Suppose `a, b ∈ Γ`, `a ≤ b`, `a ≠ b`. Write `b = φ_τ(a)` with `0 < τ < T`. By
induction, `a_k := φ_{kτ}(a)` is nondecreasing: `a_0 ≤ a_1 ≤ a_2 ≤ …`.
- If `τ/T = p/q` is rational, then `a_q = a`, so `a ≤ a_1 ≤ … ≤ a_q = a`, which forces `b = a_1 = a`.
- If `τ/T` is irrational, then `{kτ mod T}` is dense, so `a_{k_n} → a` along some `k_n → ∞`. Since `a_1 ≤ a_{k_n}`,
  letting `n → ∞` gives `b = a_1 ≤ a`, and so `a = b`.

Either case contradicts `a ≠ b`.

Consequence: `g` is never parallel to `e` on `Γ`. If `g(a) = c e` with `c ≠ 0`, then `φ_δ(a) − a = δ c e + o(δ)` is
strictly positive or strictly negative for small `δ > 0`, which would give two ordered points of Γ. Also `g ≠ 0` on Γ.

**Step 2: Γ is a graph over a plane.** Let `Π = e^⊥` and let `Q` be the orthogonal projection onto Π. If
`Q(a) = Q(b)` for `a, b ∈ Γ`, then `a − b` is a multiple of `e`, so `a, b` are ordered, so `a = b`. So `Q` is
injective on Γ. By Step 1, `(Q∘Γ)' = Q g ≠ 0`. So `J := Q(Γ)` is a regular C¹ Jordan curve in Π, and
`Γ = {q + h(q) e : q ∈ J}` for a continuous `h : J → R`.

For `v ∈ Π` put `ρ(v) = max_i v_i`. This is positive for `v ≠ 0` (because `Σ v_i = 0`), positively homogeneous, and
subadditive. A direct check gives `q + h(q)e ≤ q' + h(q')e  ⇔  h(q') − h(q) ≥ ρ(q − q')`. So Step 1 says

    (★)   h(q') − h(q) < ρ(q − q')   for all q ≠ q' in J.

**Step 3: extend h without creating order.** Define, for `p ∈ Π`,

    H(p) = min_{q ∈ J} [ h(q) + ρ(q − p) ].

- `H = h` on J. For `p = q'` take `q = q'` to get `H(q') ≤ h(q')`. For `q ≠ q'`, (★) gives `h(q) + ρ(q − q') > h(q')`.
- `H(p') − H(p) ≤ ρ(p − p')` for all `p, p'`. Take a minimiser `q*` for `p`; subadditivity gives
  `H(p') ≤ h(q*) + ρ(q* − p) + ρ(p − p')`.
- `H` is 1-Lipschitz, because `|ρ(u) − ρ(v)| ≤ |u − v|`. So `H` is differentiable almost everywhere (Rademacher).
  At such points the second bullet gives `∇H · v ≤ ρ(−v)` for every `v ∈ Π`. Here `∇H ∈ Π` is the gradient
  within Π. Taking `v = e_i − e/3` gives `(∇H)_i ≤ 1/3` for each `i`.

**Step 4: a spanning surface with normals in K.** Let `Δ ⊂ Π` be the closed region bounded by J (a closed disc, by
Jordan–Schoenflies). Define `ψ(p) = p + H(p) e`, a Lipschitz map with `ψ(J) = Γ`. Choose an orthonormal basis
`u_1, u_2` of Π with `u_1 × u_2 = e/√3`. Wherever H is differentiable,

    N(p) := ∂_1ψ × ∂_2ψ = √3 ( e/3 − ∇H(p) ).

By Step 3, every component of `N` is `≥ 0`, and `N · e = √3`. So **N(p) ∈ K \ {0} for almost every p ∈ Δ.**

**Step 5: Stokes.** Let `G = g × e`, a smooth field on R³. Along Γ we have `dw = g dt`, so

    ∮_Γ G · dw = ∫_0^T (g × e) · g dt = 0.

Stokes' theorem for the Lipschitz surface ψ gives (see the lemma below)

    ± ∮_Γ G · dw = ∫_Δ (curl G)(ψ(p)) · N(p) dp_1 dp_2.

The sign depends on whether ψ|_J runs along Γ in or against the flow direction. In either case the right side is 0.

**Step 6: the curl is positive.** For a constant vector `e`, `curl(g × e) = (Dg) e − (tr Dg) e`. Componentwise:

    (curl G)_i = Σ_{j≠i} ( ∂g_i/∂w_j − ∂g_j/∂w_j ) = Σ_{j≠i} x_j ( A_jj − s_i s_j A_ij ).

By (B) and `A_jj ≥ 0` each term is `≥ 0`, and by (S) at least one term in each component is `> 0`. So every component of curl G is
strictly positive everywhere. With `N ∈ K \ {0}` a.e., the integrand `(curl G)·N` is strictly positive a.e. on Δ.
Δ has positive area, so the integral is `> 0`. This contradicts Step 5. ∎

**Lemma (Stokes for a Lipschitz graph).** Let `ω` be a smooth 1-form on R³, `Δ` a closed Jordan region in Π with C¹
boundary J, and `ψ = id + H e` with H Lipschitz. Then `∮_J ψ*ω = ∫_Δ ψ*(dω)`, where the right side is evaluated
a.e. using `∇H`.

*Proof sketch.* Write `ω = G·dw` and set `Φ(p) = ∫_0^{H(p)} G(p + τe)·e dτ`, which is Lipschitz. Then
`ψ*ω = α + dΦ`, where `α = α_1 dp_1 + α_2 dp_2` has

    α_k(p) = G(ψ(p))·u_k − ∫_0^{H(p)} ∂_{p_k}[G(p+τe)·e] dτ.

The `dH` terms cancel exactly, so α has Lipschitz coefficients. `∮_J dΦ = 0`, because Φ∘J is absolutely continuous
and periodic. Green's theorem holds for Lipschitz coefficients on a C¹ Jordan domain. To see this, mollify α: the
boundary integral involves only α itself, so it converges uniformly, and the area integrand converges a.e. and
stays bounded. Finally, `dα = ψ*(dω)` a.e. This is the classical identity for smooth H, and both sides involve only
`H` and `∇H`. So it passes to the limit under mollification of H, in the sense of distributions. Equivalently, this
is the standard fact that Lipschitz push-forward of currents commutes with the boundary operator (Federer 1969,
§4.1). ∎

## Consequences for the module map

- **tri09 and tri01: maximum number of limit cycles = 0, exactly.** This covers all parameters with self-limited
  species (the explorer's setting `A_ii = 1`). It replaces the old entry "no Hopf point (Perron–Frobenius)". That
  entry only ruled out *small* cycles born at the equilibrium. LV3-B1 also rules out large cycles, cycles that do not
  surround a Hopf point, and cycles when there is no stable equilibrium at all.
- No Hopf bifurcation, centre, or weak focus of any order can exist in these patterns. A centre carries periodic
  orbits itself, and a weak focus of finite order (or a Hopf point) produces periodic orbits in a nearby system of
  the same pattern, which is still balanced with `A_ii > 0`. (The old Perron–Frobenius argument is now a corollary.)
- Combined with the Poincaré–Bendixson theorem for 3-dimensional cooperative systems (Hirsch; Smith 1995, Ch. 3,
  §4), applied in the `w` coordinates: **every orbit whose limit set is compact in the open orthant (bounded, and
  bounded away from extinction) has an equilibrium in its limit set.** We do not claim more than this here.

## Remark: what the proof really uses

Steps 1–6 never use the Lotka–Volterra form except through `Dg`. The same argument shows that **any** C¹
3-dimensional system `w' = g(w)` on a convex open set that is cooperative (after flipping some coordinates), with
`Σ_{j≠i} (∂g_i/∂w_j − ∂g_j/∂w_j) > 0` for every i, has no nonconstant periodic orbit. For Lotka–Volterra webs the
diagonal entries `∂g_j/∂w_j = −A_jj x_j` are exactly "self-limitation measured on a log scale". This is why the
log coordinates matter: in the raw `x` coordinates the diagonal of the Jacobian has no fixed sign. Some
hypothesis of this kind is needed: Smale's construction embeds any planar flow, periodic orbits included, in a
3-dimensional competitive system, and reversing time turns it into a cooperative system with periodic orbits.

## Where this sits in the literature

- **Method:** the Stokes/curl lemma of Busenberg and van den Driessche (1993). It was used by van den Driessche and
  Zeeman (SIAM J. Appl. Math. 58, 1998) for 3 competitors, and by Gyllenberg, Yan and Wang (Physica D 221, 2006)
  for competitor–competitor–mutualist webs. Those papers take the spanning surface from an invariant manifold that
  exists because the system is *dissipative*. Here we build the surface directly from the periodic orbit (Steps 2–4),
  so no boundedness is needed. With the field `G = g × e` in log coordinates, the growth rates drop out of the curl.
- **Known global results for cooperative LV:** Smith (SIAM J. Appl. Math. 46, 1986) handles positive growth rates:
  the coexistence point is globally stable iff the matrix is stable. Jiang and Tu (2000) handle growth rates of any
  sign, but only for global stability. Liang and Jiang (Nonlinear Anal. 51, 2002) classify 3-dimensional type-K
  monotone LV systems into 16 classes. That classification very likely contains "no periodic orbits" in its
  (finite-dynamics) setting; the paper is paywalled and we have not read it. Liang, Jiang and Zhang (Bull. Sci. Math.
  2024; Canad. J. Math. 2025) treat the special case of equal growth rates.
- **Novelty: not established.** The statement is short and may be folklore. We found no source that states it for
  all growth rates without a dissipativity assumption. We record it as "proved in-house, novelty unknown". It should
  not be described as new until an expert has looked.

## Numerical companion

`explorer/lv3-limit-cycles/balanced_check.py` (about 10 s) checks three things:

1. The curl identity of Step 6, against finite differences, on 3000 random balanced webs. It also checks
   positivity. Result: 0 failures.
2. A control. For the certified `tri03` order-7 web (7 small limit cycles), no sign flip makes it balanced, and
   for every flip the curl has negative components. The argument correctly fails there.
3. 900 forward and backward simulations of random `tri01`/`tri09` webs with growth rates of both signs.
   Results: 48 settle, 401 go to the boundary, 451 run off, **0 stay bounded without settling**.

Output of `balanced_check 1.0`:

    1. curl identity + positivity: 0 failures in 3000 random balanced webs
    2. control (tri03 order-7 web, known to cycle): argument fails as it should: True
    SELFTEST PASS (identity and control)
    3. simulation outcomes (150 webs x 3 starts x forward/backward): {'to boundary': 401, 'runs off': 451, 'settles': 48}
       bounded non-convergent orbits: 0

## For the Auditor

Points worth attacking:
- Step 1 for a merely cooperative (not necessarily irreducible) field.
- The direction of the inequality in Step 3 and the bound `(∇H)_i ≤ 1/3`.
- The orientation bookkeeping in Step 5.
- The Lipschitz Stokes lemma.

## References

- S. Busenberg, P. van den Driessche, *A method for proving the non-existence of limit cycles*, J. Math. Anal. Appl.
  172 (1993) 463–479.
- P. van den Driessche, M. L. Zeeman, *Three-dimensional competitive Lotka–Volterra systems with no periodic
  orbits*, SIAM J. Appl. Math. 58 (1998) 227–234.
- M. Gyllenberg, P. Yan, Y. Wang, *Limit cycles for competitor–competitor–mutualist Lotka–Volterra systems*,
  Physica D 221 (2006) 135–145.
- H. L. Smith, *Monotone Dynamical Systems*, AMS Math. Surveys Monogr. 41 (1995).
- H. L. Smith, *On the asymptotic behavior of a class of deterministic models of cooperating species*, SIAM J.
  Appl. Math. 46 (1986) 368–375.
- X. Liang, J. Jiang, *The classification of the dynamical behavior of 3-dimensional type K monotone
  Lotka–Volterra systems*, Nonlinear Anal. 51 (2002) 749–763.
- H. Federer, *Geometric Measure Theory*, Springer (1969).
