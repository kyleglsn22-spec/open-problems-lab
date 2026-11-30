# Reintroduction window, one species: proof of the deadline formula (RW-1)

Plain summary: a species keeps up its own habitat, and the habitat decays while the species is gone. We prove that,
when habitat change is slow and the release is small (as small as `exp(-theta/eps)`), a reintroduction after an absence
`T` succeeds exactly when `G(h* e^{-eps T}) > theta`. Here `G` is the population's accumulated growth while the habitat
decays down to the rebuild threshold. So the critical absence time satisfies `eps T* -> tau*(theta)` as `eps -> 0`.

## Model and assumptions

    x' = x (a + b h - c x)                 (population)
    h' = eps (H(x) - h),  H(x) = x/(x + kappa)   (habitat)

with `a < 0 < b`, `c, kappa, eps > 0`, state space `x > 0`, `0 < h < 1`. Write

* `x_b(h) = (a + b h)/c` (where `x' = 0` with `x > 0`), `x_H(h) = kappa h/(1 - h)` (where `h' = 0`);
* `h_c = -a/b` (break-even habitat for a rare population, `x_b(h_c) = 0`).

Interior equilibria are the `h` in `(0, 1)` with `x_b(h) = x_H(h)`, `x_b(h) > 0`. Since `x_b` is linear and `x_H` is
strictly convex, `x_b - x_H` is strictly concave, so there are at most two.

**Assumption (A).** There are exactly two: `h_s < h*`. Then `x_b - x_H < 0` on `(0, h_s)` and on `(h*, 1)`, and `> 0` on
`(h_s, h*)` (concavity; at `h -> 0` the difference is `a/c < 0`). Write `x_s = x_b(h_s)`, `x* = x_b(h*)`. Note
`h_c < h_s`, because `x_b(h_s) = x_H(h_s) > 0`.

The removal protocol: during an absence of length `T` the species is at `x = 0`, so `h` decays exactly as
`h_T = h* e^{-eps T}`. Then `x0` individuals are released at `(x0, h_T)`.

Define, for `h > 0`,

    Phi(h1, h2) = integral from h2 to h1 of (a + b s)/s ds = a ln(h1/h2) + b (h1 - h2),
    G(h) = Phi(h, h_s).

`G(h_s) = 0` and `G'(h) = (a + b h)/h > 0` for `h > h_c`, so `G` is strictly increasing on `[h_s, 1)`.

## Theorem (RW-1, one species)

Assume (A). Fix `h_T` in `(0, 1)` and `theta > 0`.

1. If `h_T > h_s` and `G(h_T) > theta`, there is `eps0 > 0` such that for every `eps < eps0` the solution from
   `(e^{-theta/eps}, h_T)` converges to the coexistence state `(x*, h*)` (**success**).
2. If `h_T <= h_s`, or `G(h_T) < theta`, there is `eps0 > 0` such that for every `eps < eps0` the solution converges
   to `(0, 0)` (**failure**).

**Corollary (critical absence time).** Suppose `G(h*) > theta`, and let `h_T*` in `(h_s, h*)` be the unique solution of
`G(h_T*) = theta`. Put `tau* = ln(h*/h_T*)`. For every `nu > 0` there is `eps0` such that for `eps < eps0`, releasing
`e^{-theta/eps}` individuals after an absence `T` succeeds if `eps T <= tau* - nu` and fails if `eps T >= tau* + nu`.
So `eps T*(eps) -> tau*`. If `G(h*) < theta`, every release fails for small `eps`, even with no delay.

(Proof of the corollary: `h_T = h* e^{-eps T}` is decreasing in `T` and `G` is increasing, so the two cases are
`G(h_T) >= G(h* e^{-tau* + nu}) > theta` and `G(h_T) <= G(h* e^{-tau* - nu}) < theta` (or `h_T <= h_s`). For `h_T <= h_s`, a single `eps0` works for all such
`h_T` at once: failure follows from `e^{-theta/eps} < x_s` alone (Lemma 6). The remaining ranges of `h_T` are compact
(`[h* e^{-tau* + nu}, h*]` for success, `[h_s, h* e^{-tau* - nu}]` for failure). On these, `eta`, `eta'`, `X` and `m` in the proof below can
be chosen uniformly by using the worst endpoint, because `Phi(h_T, h) = G(h_T) - G(h)` is increasing in `h_T`.
`tau_eta` and `tau_f` are bounded by `ln(h*/h_s) + 1`.)

For small `theta`, `G(h) ~ (a + b h_s)(h - h_s)/h_s`, which gives the field form
`T* ~ (1/eps) ln(h*/h_s) - ln(1/x0)/lambda(h_s)` with `lambda(h_s) = a + b h_s = c x_s`. The theorem is a statement
about the leading order only. The `x_s` inside the logarithm in the README's formula is a lower-order refinement and
is not covered here.

## Step 1: two trapping regions

**Lemma 1.** The closed sets (within the open quadrant)

    V = { (x, h) : h >= h_s, x >= x_s },
    D = { (x, h) : 0 < h <= h_s, 0 < x <= x_H(h) }

are forward invariant.

*Proof.* `V`. On the edge `h = h_s`, `x >= x_s`: `h' = eps (H(x) - h_s) >= eps (H(x_s) - h_s) = 0`, since `H` is
increasing and `H(x_s) = h_s`. On the edge `x = x_s`, `h >= h_s`: `x' = c x_s (x_b(h) - x_s) >= 0`, since `x_b` is
increasing and `x_b(h_s) = x_s`. The vector field points into `V` or along it on both edges. For a closed set with
piecewise smooth boundary this is enough by the standard sub-tangency (Nagumo) criterion, because the field is locally
Lipschitz.

`D`. On the edge `h = h_s`, `x <= x_s`: `h' = eps (H(x) - h_s) <= 0`. On the edge `x = x_H(h)` with `0 < h < h_s`:
`x' = c x (x_b(h) - x_H(h)) < 0` by (A), and `x_H` is increasing. So the field points into `D`. The axes `x = 0` and
`h = 0` are invariant, so solutions cannot leave through them in finite time. ∎

**Lemma 2 (no cycles).** The system has no periodic orbit and no cycle of separatrices in the open quadrant.

*Proof.* Dulac function `B = 1/x`:
`div(B f) = d/dx (a + b h - c x) + d/dh (eps (H(x) - h)/x) = -c - eps/x < 0`. ∎

**Lemma 3.** Every forward orbit is bounded and stays a positive distance from the edge `h = 1`.

*Proof.* Since `h < 1`, `x' < 0` whenever `x > (a + b)/c`, so `x <= X_max := max(x(0), (a + b)/c)`. Then
`h' = eps (H(x) - h) <= eps (H(X_max) - h)` with `H(X_max) < 1`, so `h <= max(h(0), H(X_max)) < 1`. ∎

**Lemma 4 (local stable manifold of the saddle).** `(x_s, h_s)` is a saddle. Its stable eigenvector `(v1, v2)` has
`v1 v2 < 0`, so near the saddle the stable manifold lies in `{x > x_s, h < h_s}` ∪ `{x < x_s, h > h_s}` (apart from the
saddle itself). That set does not meet `V` or `D`.

*Proof.* The Jacobian at the saddle is `J = [[-c x_s, b x_s], [eps H'(x_s), -eps]]`. Its determinant
`eps x_s (c - b H'(x_s))` is negative. Indeed `x_b - x_H` is strictly concave and has roots `h_s < h*`, so its derivative at `h_s` is strictly
positive: `b/c > x_H'(h_s) = 1/H'(x_s)` (since `x_H` is the inverse function of `H`), that is, `b H'(x_s) > c`. So the eigenvalues are `mu_s < 0 < mu_u`, with `mu_s + mu_u = -c x_s - eps`, hence
`mu_s < -c x_s`. The first row of `(J - mu_s) v = 0` gives `(-c x_s - mu_s) v1 + b x_s v2 = 0`, with
`-c x_s - mu_s > 0` and `b x_s > 0`. So `v1` and `v2` have opposite signs. Points of `V` near the saddle have
`x >= x_s` and `h >= h_s`. Points of `D` near it have `h <= h_s` and `x <= x_H(h) <= x_s`. ∎

**Proposition 5.** Every orbit that enters `V` converges to `(x*, h*)`, and every orbit that enters `D` converges to
`(0, 0)`. The only exception is the saddle point itself.

*Proof.* **V.** Take an orbit in `V`. By Lemma 1 it stays in `V`. By Lemma 3 it stays in a compact subset of `V`,
which lies in the open quadrant because `x >= x_s > 0` there. `V` is simply connected and the Dulac function of
Lemma 2 is smooth on it. So by Poincaré–Bendixson with Dulac's criterion, which rules out periodic orbits and also
cycles of separatrices (homoclinic or heteroclinic loops), the omega-limit set is a single equilibrium. The equilibria
in `V` are the node and the saddle. If it were the saddle, the orbit would lie on the saddle's stable manifold, so
eventually in its local part. By Lemma 4 that part is disjoint from `V`, which contradicts forward invariance. So the
orbit converges to `(x*, h*)`.

**D.** Inside `D` we have `x <= x_H(h)`, that is, `H(x) <= h`, so `h' <= 0`. Along an orbit in `D`, `h(t)` is
non-increasing and has a limit `h_inf >= 0`. The omega-limit set `W` is nonempty, compact (Lemma 3), invariant, and
contained in the closure of `D` within the plane, and `h = h_inf` on `W`. If `h_inf > 0`: points of `W` with `x = 0`
would have the invariant orbit `(0, h_inf e^{-eps t})`, so `h` would not be constant on it. Hence `W` lies in `x > 0`,
`h' = 0` on `W`, so `x = x_H(h_inf)` on `W`, and `W` is a single equilibrium in the closure of `D`. The only candidate
with `h_inf > 0` is the saddle, which is ruled out as for `V` (Lemma 4 shows that its local stable manifold misses `D`).
So `h_inf = 0`, and then `x <= x_H(h)` forces `x -> 0`. The orbit converges to `(0, 0)`. ∎

So success and failure are both certified the moment the orbit enters `V` or `D`.

**Lemma 6 (low habitat, small population).** Every orbit starting in `E = { 0 < h <= h_s, 0 < x < x_s }` converges
to `(0, 0)`.

*Proof.* `E` together with its edge `x = x_s` is forward invariant. At `x = x_s` with `h < h_s`, `x' = c x_s (x_b(h) - x_s) < 0`,
and at `h = h_s`, `h' = eps (H(x) - h_s) <= 0` for `x <= x_s`. If the orbit enters `D` we are done by Proposition 5.
Otherwise it stays in `E \ D`, where `x > x_H(h) > x_b(h)` by (A). So `x' < 0` and `h' > 0` there, both coordinates
are monotone, and the orbit converges to an equilibrium `(x_inf, h_inf)` with `x_inf < x_s` and
`0 < h(0) <= h_inf <= h_s`. No equilibrium has these properties: the saddle has `x = x_s`, and `(0, 0)` has `h = 0`.
So the orbit enters `D`. ∎


## Step 2: the slow passage while the population is rare

Use slow time `tau = eps t` and `y = ln x`. Fix a level `X` with `0 < X < min(x_s, kappa)`. As long as `x <= X`:

    -eps h <= dh/dt <= eps (X/kappa - h)
    =>  h_T e^{-tau} <= h(tau) <= h_T e^{-tau} + X/kappa,                          (B1)

    a + b h - c X <= dy/dt <= a + b h
    =>  -theta + Phi(h_T, h_T e^{-tau}) - c X tau  <=  eps y(tau)  <=  -theta + Phi(h_T, h_T e^{-tau}) + (b X/kappa) tau,   (B2)

using `y(0) = -theta/eps` and `Phi(h_T, h_T e^{-tau}) = integral_0^tau (a + b h_T e^{-s}) ds`.

### Success (part 1)

Let `h_T > h_s` and `G(h_T) = theta + 3 gamma` with `gamma > 0`. `Phi(h_T, .)` is continuous, so pick `eta > 0` with
`h_s + eta < h_T` and `Phi(h_T, h_s + eta) >= theta + 2 gamma`. Let `tau_eta = ln(h_T/(h_s + eta))`. Choose `X` so
small that `c X tau_eta <= gamma` (and `X < x_s`). Suppose `x <= X` on all of `[0, tau_eta]`. Then (B2) at `tau_eta`
gives `eps y >= gamma`, so `x >= e^{gamma/eps} > X`, a contradiction. So there is a first time `tau_1 <= tau_eta`
with `x = X`, and by (B1) `h(tau_1) >= h_T e^{-tau_1} >= h_s + eta`.

*Take-off.* From `(X, h_1)` with `h_1 >= h_s + eta`, let `m = x_b(h_s + eta/2) - x_s > 0`. While `h >= h_s + eta/2`
and `x < x_s`, we have `x' >= c x (x_b(h_s + eta/2) - x) >= c m x`. So `x` reaches `x_s` within fast time
`T_j = ln(x_s/X)/(c m)`, which does not depend on `eps`. Over that time `h' >= -eps h >= -eps`, so `h` drops by at most
`eps T_j`. Take `eps < eta/(2 T_j)`. Then `h` stays above `h_s + eta/2` until `x = x_s`, and that point lies in `V`.
By Proposition 5 the orbit converges to `(x*, h*)`. ∎

### Failure (part 2)

If `h_T <= h_s`: as soon as `e^{-theta/eps} < x_s`, which holds for small `eps` uniformly in `h_T`, the starting
point lies in `E`, and Lemma 6 gives failure.

Otherwise, let `h_T > h_s` and `G(h_T) = theta - 3 gamma` with `gamma > 0`. Pick `eta'` in `(0, h_s - h_c)` with
`Phi(h_T, h_s - eta') <= theta - 2 gamma`. Let `tau_f = ln(h_T/(h_s - eta'))`. On `[0, tau_f]` the level
`h_T e^{-tau}` stays above `h_c`, so `Phi(h_T, h_T e^{-tau})` is increasing in `tau` and at most `theta - 2 gamma`.
Choose `X` so small that `(b X/kappa) tau_f <= gamma` and `X/kappa < eta'/2`. As long as `x <= X` on `[0, tau]` with
`tau <= tau_f`, (B2) gives `eps y <= -gamma`, so `x <= e^{-gamma/eps}`. For `eps` small this is `< X`, so by
continuity `x <= e^{-gamma/eps}` on all of `[0, tau_f]`. At `tau_f`, (B1) gives
`h_s - eta' <= h <= h_s - eta' + X/kappa < h_s - eta'/2`. Then `x <= e^{-gamma/eps} <= x_H(h_s - eta') <= x_H(h)` for
`eps` small, so the point is in `D`. By Proposition 5 the orbit converges to `(0, 0)`. ∎

## Remarks

* Nothing beyond Poincaré–Bendixson, a Dulac function and two comparison inequalities is used. No Fenichel or
  entry–exit theory is needed, because the trapping regions `V` and `D` replace the slow-manifold analysis.
* Ecologically: `h_s` is the **rebuild threshold**. It is the habitat level of the saddle, where an established but
  sparse population exactly balances habitat decay. It is higher than the rare-individual break-even `h_c`. The rare
  population's log-abundance gains `Phi(h_T, h)/eps` while the habitat slides from `h_T` down to `h`. Success means
  it gains `theta/eps` (that is, `ln(1/x0)`) before the habitat passes `h_s`.
* Lemma 1 and Proposition 5 hold for every `eps > 0`, not only asymptotically. So for any concrete `eps` and `x0`, a
  validated integration that reaches `V` or `D` certifies the outcome rigorously. That is a route to certified
  examples, and to a certified version of the 3-species second windows (RW-2) after a suitable generalisation of `V`
  and `D`.
* Numerical illustration: `explorer/reintroduction/theorem_check.py`. With `x0 = e^{-theta/eps}`, the simulated
  `eps T*` approaches `tau*` linearly in `eps`. For `a = -0.5, b = 2, c = 1, kappa = 0.2, theta = 0.1`:
  `eps T* = 0.841, 0.732, 0.686, 0.666, 0.656` for `eps = 0.02, ..., 0.00125`, against `tau* = 0.6465`.
* Not covered: the 3-species version (residents moving during the absence and after release), and the
  next-order term in the README's formula.
