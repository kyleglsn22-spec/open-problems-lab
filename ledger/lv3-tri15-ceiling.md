---
problem: Is 3 the most small limit cycles in the 3-species predation loop (tri15)?
parent: ledger/lv3-limit-cycles.md
result_id: LV3-C1 (conjecture) with two proved centre mechanisms
lean_statement: none
status: conjecture; centre mechanisms (a), (b) internal audit PASS (eacfa86)
numerics: explorer/lv3-limit-cycles/tri15_centres.py
---

# The predation loop and a possible ceiling of 3

## In plain terms

Pattern `tri15` is the rock-paper-scissors food web: 1 eats 2, 2 eats 3, 3 eats 1, and every species is
self-limited. We have certified a weak focus of order 3 there, which gives 3 small limit cycles (LV3-11). Every
attempt to push to order 4 instead lands on a *centre*: a web where the oscillation neither grows nor decays, so
it produces no further limit cycles. We found two ecological mechanisms that create these centres, and we prove
both below:

- **Equal growth rates** (`r_1 = r_2 = r_3`).
- **Carrying capacities on an invariant plane**: the plane through the three single-species carrying capacities
  `K_i = r_i / A_ii` is invariant and passes through the coexistence point.

**Conjecture LV3-C1.** In `tri15`, on the Hopf surface with the pattern's signs, `L1 = L2 = L3 = 0` implies a
centre of type (a) or (b). In particular **no weak focus of order 4 or more exists, so at most 3 small limit
cycles bifurcate from a weak focus** of the predation loop.

If proved, this would be the first ceiling for any 3-species web that can cycle. It is **not proved**.

## Theorem (the two centre mechanisms)

Let `x' = x∘(r − A x)` on the open orthant have an interior equilibrium `p`, where `A p = r`. Suppose the
Jacobian `−diag(p) A` has eigenvalues `±iω` (ω > 0) and `−τ` (τ ≠ 0). Then `p` is a **centre**: it is surrounded by
a continuum of periodic orbits on a centre manifold, so every focus quantity `L_k` vanishes. This
holds in either of these cases:

**(a) equal growth rates**, `r_1 = r_2 = r_3 = ρ ≠ 0`;

**(b) invariant carrying-capacity plane**: with `K_i = r_i / A_ii ≠ 0`, the plane `Π = {Σ x_i / K_i = 1}` is
invariant and contains `p`.

*Proof of (a).* Write `σ = Σ x_i` and `y = x/σ`, a point of the open simplex Δ. A direct computation gives

    y_i' = σ · y_i ( (−A y)_i − y·(−A y) ),        σ' = σ (ρ − σ · y·A y).

The `y`-equation is σ times the replicator equation for the payoff matrix `−A`. The 3-strategy replicator equation
is orbitally equivalent to a 2-dimensional Lotka–Volterra system (Hofbauer–Sigmund 1998, Thm 7.5.1). The point
`ŷ = p/Σp` is an interior rest point of it. Since `J p = −diag(p) A p = −ρ p`, the ray through p is the real eigendirection (eigenvalue `−ρ = −τ`), so the
linearisation of the projected flow at ŷ is the quotient map, with eigenvalues `±iω` up to the positive time factor. A 2D
Lotka–Volterra system with an interior rest point is either free of periodic orbits or has a Dulac function with
divergence `δ·w`, where δ is the trace at the rest point (Hofbauer–Sigmund, §5.2). At a pair `±iω`, δ = 0. The
system is then Hamiltonian after multiplying by w, so ŷ is a centre: it is surrounded by periodic orbits `γ_c`
filling a punctured disc.

Over each `γ_c` the cone `{s·y : s > 0, y ∈ γ_c}` is invariant. On it, σ obeys the scalar periodic equation
`σ' = σ(ρ − σ q(t))`, where `q = y·A y` is evaluated along `γ_c` (in rescaled time). Near ŷ, q is close to
`ŷ·Aŷ = ρ/Σp`, which has the sign of ρ. In the time `ds = σ dt` this is the *linear* periodic equation
`dσ/ds = ρ − q(s) σ`, which has exactly one periodic solution, and it is positive (it tends to Σp as `γ_c → ŷ`).
It attracts when ρ > 0 and repels when ρ < 0. Only its existence is needed. This yields one periodic orbit of the 3D system on each cone. Together these
form a continuum of periodic orbits accumulating at p, so p is a centre. ∎

*Proof of (b).* Π is an invariant 2-plane through p, so its tangent plane at p is a real 2-dimensional invariant
subspace of the Jacobian. With eigenvalues `±iω, −τ` and τ ≠ 0, the only such subspace is the centre eigenspace.
On Π, substitute `x_3 = K_3 (1 − x_1/K_1 − x_2/K_2)`. The restricted flow is
`x_i' = x_i (r_i − Σ_j A_ij x_j)` for i = 1, 2, with `x_3` substituted, with affine per-capita rates, which is a 2D Lotka–Volterra system.
Its rest point p has eigenvalues `±iω`. As in (a), a 2D Lotka–Volterra system at such a point is a centre, and its
periodic orbits lie in Π. So p is a centre. ∎

Both mechanisms are classical in spirit. (a) is the standard Lotka–Volterra/replicator correspondence for equal
growth rates, and (b) is the flat case of the carrying simplex. We record them because they are exactly the
obstructions found by the searches.

## Evidence for the conjecture

The food-web thread started from order-3 points with both signs of L3 and drove L3 to 0 while holding L1 = L2 = 0.
In 6 of 6 runs, L4, L5 and L6 then also vanished, to about 1e−40 to 1e−60 at 60 digits. Runs that pin L4 fail to
converge.

`tri15_centres.py` checks each of the six resulting points (`logs/tri15_centre_points.json`) against the two
mechanisms:

| run | equal-growth defect | invariant-plane defect | mechanism |
| --- | --- | --- | --- |
| s1 start 2 | 0.81 | 5e−51 | (b) |
| s6 start 1 | 4e−33 | 0.99 | (a) |
| s2 start 1 | 0.90 | 1e−51 | (b) |
| s5 start 0 | 0.86 | 2e−39 | (b) |
| s5 start 2 | 0.83 | 1e−50 | (b) |
| s2 start 0 | 0.0 | 1.1 | (a) |

The script also builds fresh random members of each family at a Hopf point. For all of them L1..L4 come out at
about 1e−50, which confirms numerically that both families are centres.

## Proved special case (LV3-C2)

In the 3-parameter sub-family with equal self-limitation and equal conversion efficiency, L1 < 0 at every Hopf point except the symmetric centre line, so the cap there is 1 (`ledger/lv3-tri15-slice-cap.md`). Exact L1 on that family has 157 terms (degree 11), and the proof is a 2-level cylindrical decomposition plus a critical-point check. The same pipeline is the natural route to larger slices that contain order-3 points.

## Why it is not proved yet, and what would prove it

A proof must show that the real variety `{Hopf, L1 = L2 = L3 = 0}` lies inside (a) ∪ (b), within the sign region.
This is a centre–focus problem in 7 parameters. Size check: L1 alone, written as a rational function of the 8
entries before using the Hopf relation, has a numerator of about 35,000 terms. L2 and L3 will be far larger, so a
direct primary decomposition (Singular is installed and ready) is very unlikely to finish. More promising routes:
- A parametrisation adapted to the two families. Coordinates in which (a) and (b) become coordinate hyperplanes
  might make L1, L2, L3 factor visibly.
- Numerical algebraic geometry (witness sets for `{L1 = L2 = L3 = 0}`). This would give strong evidence that the
  variety has no other components; certified versions exist but are heavy.
- Restricted slices with fewer parameters (for example, fixing all A_ii = 1) as a first proved case.

## References

- J. Hofbauer, K. Sigmund, *Evolutionary Games and Population Dynamics*, Cambridge (1998): §5.2 (2D LV and Dulac
  functions), Thm 7.5.1 (replicator ↔ LV).
- Search data: `explorer/lv3-limit-cycles/logs/tri15_s*.jsonl`, `certs/tri15_order3.json` (LV3-11).
