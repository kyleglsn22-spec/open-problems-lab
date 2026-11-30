---
problem: Proved caps on limit cycles for 4-species Lotka–Volterra food webs
parent: ledger/lv4-limit-cycles.md
result_id: LV4-C1, LV4-C2 (proposed ids; the 4-species hunt thread owns LV4 numbering)
lean_statement: none
status: LV4-C1 proved on paper (classical ingredients), LV4-C2 exact computer algebra; both with numerical cross-checks; awaiting internal audit
code: explorer/lv4-limit-cycles/equal_growth.py, ring_cap.py, exact_l1n.py
---

# Proved cycle caps for 4-species webs: equal growth rates and symmetric rings

## In plain terms

The certified 4-species records (10 to 13 small cycles around one coexistence point, `ledger/lv4-limit-cycles.md`)
are all lower bounds. This entry proves the first **upper-bound statements** for 4-species webs. They are about a
classic modelling assumption, **equal intrinsic growth rates**. In neutral-style models, every species grows at the
same per-capita rate when rare.

1. **Equal growth rates add nothing beyond 3 species.** If all four species have the same intrinsic growth rate,
   the four populations' *proportions* move exactly like a 3-species Lotka–Volterra web, with time sped up or slowed
   down. A coexistence point of the 4-species web has exactly as many small cycles as the corresponding point of
   that 3-species web. Conversely, *every* 3-species web, of any sign pattern, arises this way, even from a web of four
   competitors. So the most small cycles any equal-growth 4-species web can have equals the most any 3-species web
   can have. Today that number is known to be at least 8. In particular, **four competitors with equal growth rates can
   carry 8 small cycles**: the certified 3-species order-8 points lift to them.
2. **One non-selective species kills every cycle.** Suppose that, in addition, one species has the *same*
   per-capita effect on each of the other three. Examples are a top predator with the same attack rate on every prey,
   a shared prey that feeds every consumer equally, or a competitor that is equally strong against everyone. Then the
   web has **no limit cycle at all, of any size**. Any oscillation it has comes in a continuous family of neutral
   cycles, like the classic predator–prey rings, so none is isolated and none attracts. Every Hopf point is a centre.
3. **Symmetric rings have at most one small cycle (LV4-C2, exact).** Four species in a ring where every species
   plays the same role, with any mix of competition, predation or mutualism: every Hopf point is a weak focus of
   order exactly 1. So at most one small cycle appears, and it is stable whenever the equilibrium loses stability by
   oscillation. (In 3-species rings these points are neutral centres instead.)

**What this says about the records.** The certified 4-species points with 10 to 13 cycles all have unequal growth
rates, and they have to. If every 3-species web had at most 8 small cycles (we know of none with more), then
**differences in growth rates would be a necessary ingredient** for the 9 to 13 cycles we found. In ecological terms,
the extra richness of 4-species webs comes from mixing fast and slow species, not from the fourth link pattern alone.

**Scope.** Statement 1 is an exact equivalence, not a numerical cap, because no upper bound for 3-species webs is
known. Any future 3-species cap transfers to equal-growth 4-species webs automatically. Statement 2 is a true cap, 0,
and it is global: it covers cycles of any size, not only small ones. Both hold for every sign pattern, with
self-limitation or without it.

## Setting

    x_i' = x_i ( r_i − Σ_j a_ij x_j ),   i = 1..4,   on the open orthant R^4_+.

"Equal growth rates" means `r_1 = r_2 = r_3 = r_4 = ρ`. In the lab's normalised form `x' = x∘A(1 − x)` the growth
rates are the row sums of A, so equal growth rates means equal row sums. Sign convention: `a_ij > 0` means species j
harms species i.

## Theorem LV4-C1

Assume `r_1 = … = r_4 = ρ`. Fix a reference species k, and write `π(x) = (x_i / x_k)_{i≠k}`.

**(a) Projection.** Under the time change `dτ = x_k dt`, π maps orbits onto orbits of the 3-species
Lotka–Volterra system

    y_i' = y_i ( r'_i − Σ_{j≠k} a'_ij y_j ),    r'_i = a_kk − a_ik,    a'_ij = a_ij − a_kj     (i, j ≠ k).

**(b) Same small cycles.** Let p be an interior equilibrium of the 4-species web, with Jacobian eigenvalues `±iω`
(ω > 0) and two more off the imaginary axis. Then `y* = π(p)` is an interior equilibrium of the image, with eigenvalues
`±iω/p_k` and one more off the imaginary axis. The weak-focus orders of p and y* are equal, and the signs of their
first nonzero focus quantities agree. In particular p is a centre if and only if y* is. (Weak-focus order k means
`L_1 = … = L_{k−1} = 0 ≠ L_k`. Exactly k small cycles can be made to appear near the point, and no more.)

**(c) Every 3-species web arises, even from four competitors.** Let a 3-species system `(r', A')` have an interior
equilibrium y*. Pick `K > max |a'_ij|` and `a_44 > max(0, max r'_i)`, and set

    a_4j = K,   a_ij = a'_ij + K,   a_i4 = a_44 − r'_i     (i, j ≤ 3),   ρ = K Σ_j y*_j + a_44.

All 16 entries are positive, so every pair competes. All four growth rates equal ρ > 0, `p = (y*, 1)` is an interior
equilibrium, and the image of the web with reference species 4 is `(r', A')`. Its extra eigenvalue is `−ρ < 0`.

**Corollary 1.** Taken over all equal-growth 4-species webs, or only over equal-growth webs of four competitors, the
largest weak-focus order equals the largest over all 3-species Lotka–Volterra webs, whatever their sign patterns. It
is at least 8. The certified points `tri02_order8` and `tri10_order8` lift by (c) to four competitors with equal
growth rates and order 8. Cyclicity inside the equal-growth class matches too.

**(d) No limit cycles with a non-selective species.** Assume moreover that some species k has the same effect on all
the others, `a_ik = κ` for every `i ≠ k`. Then the system has **no isolated periodic orbit** in the open orthant, so
no limit cycle of any size. Every Hopf point is a centre.

## Proof

**(a)** For i ≠ k, `y_i'/y_i = x_i'/x_i − x_k'/x_k = (ρ − (Ax)_i) − (ρ − (Ax)_k) = Σ_j (a_kj − a_ij) x_j`. The common
growth rate cancels, and this is the only place where equal growth rates are used. Write `x_j = x_k y_j` (with
`y_k = 1`):

    y_i'/y_i = x_k [ (a_kk − a_ik) − Σ_{j≠k} (a_ij − a_kj) y_j ] = x_k ( r'_i − Σ_j a'_ij y_j ).

Since `x_k > 0`, the factor is a positive time change. `equal_growth.py` checks this identity symbolically.

**Radial structure (used below).** Write `x = σ·(y, 1)` with `σ = x_k`. Then

    dy/dτ = F_Y(y)  (the image system),       dσ/dτ = ρ − q(y) σ,    q(y) = (A·(y,1))_k.         (*)

Along any orbit of the image, σ obeys a **linear** scalar equation.

**(b)** Let `J = −diag(p) A` be the Jacobian at p. Since `Ap = ρ1`, `J p = −ρ p`, so the ray through p is an
eigendirection with eigenvalue −ρ. The map π is homogeneous of degree 0, so `Dπ(p)` is onto with kernel `span(p)`.
Differentiating the orbit relation at p gives `Dπ(p) J = p_k J_Y Dπ(p)`. So `p_k J_Y` is the map that J induces on
`R^4 / span(p)`. The eigenvalues of `J_Y` are therefore those of J with one copy of −ρ removed, each divided by p_k.
The pair `±iω` is not −ρ, because ρ is real. If it were ρ = 0, J would have a zero eigenvalue, which is excluded.

Let `W^c` be a C^N centre manifold of p, for N large. Its tangent space `E^c` meets `span(p)` only in 0, so
`Dπ(p)|E^c` is an isomorphism onto the centre eigenspace `E^c_Y` of y*. So `M = π(W^c)` is, near y*, a C^N surface
tangent to `E^c_Y`. It is locally invariant, because π maps orbits to orbits. The Taylor coefficients of a locally
invariant manifold tangent to `E^c_Y` are fixed order by order by the homological equations. Their divisors are
`(m_1 − m_2) iω/p_k − μ`, where μ is the third eigenvalue of `J_Y`, so they are nonzero. Hence M has the N-jet of a
centre manifold of y*. The focus quantities `L_1 … L_{(N−1)/2}` depend only on that jet, so they can be computed on M.

Now π restricted to W^c is a C^N diffeomorphism onto M. It carries the flow to the image flow, up to the positive
time change `x_k`. So the Poincaré return maps on corresponding transversal arcs are C^N-conjugate, and their
displacement functions vanish at the focus to the same order. That order is `2m+1` for a weak focus of order m. The
sign of the first nonzero focus quantity says whether nearby orbits spiral in or out, and a positive time change
preserves that. Finally, π maps periodic orbits on W^c to periodic orbits on M and back, so p is a centre (a punctured
neighbourhood in W^c filled with periodic orbits) exactly when y* is. ∎(b)

**(c)** Check directly. For i ≤ 3,
`(Ap)_i = Σ_j (a'_ij + K) y*_j + a_44 − r'_i = r'_i + K Σ y*_j + a_44 − r'_i = ρ` (using `A'y* = r'`), and
`(Ap)_4 = K Σ y*_j + a_44 = ρ`. Reference 4 gives `a_44 − a_i4 = r'_i` and `a_ij − a_4j = a'_ij`. Entries:
`a'_ij + K > 0`, `a_i4 = a_44 − r'_i > 0`, and `K, a_44 > 0`. By the proof of (b), the eigenvalues of the 4-species
web are those of the image (times p_4 = 1) together with −ρ. ∎(c)

**(d)** Take k as the reference species. The image has `r'_i = a_kk − κ` for every i, so it again has equal growth
rates. Apply (a) to the image with a second reference species m. This gives a **2-species** Lotka–Volterra system Z.
At each step the radial equation (*) holds, with `ρ' = a_kk − κ` at the second step.

*Step 1: planar Lotka–Volterra systems have no isolated periodic orbits.* A periodic orbit γ of a planar system
surrounds an equilibrium, which here must be interior. If the 2×2 interaction matrix is singular, the interior
equilibria fill a line segment running out to the boundary of the quadrant or to infinity, and that segment would
cross γ. So the matrix is nonsingular, and there is a Dulac function `B = z_1^{α−1} z_2^{β−1}` with
`div(B F_Z) = δ B` for a constant δ (Hofbauer–Sigmund 1998, §5.2; solve two linear equations for α, β). If δ ≠ 0,
Bendixson–Dulac rules out γ. If δ = 0, `B F_Z` is divergence-free on the simply connected quadrant, so it has a first
integral H. H is constant on orbits, and ∇H ≠ 0 on γ because γ contains no equilibrium. Near a compact regular level
component the level sets are closed curves without equilibria, so they are periodic orbits. **So γ lies in a
continuous family of periodic orbits.** At a Hopf point the trace of the Jacobian is 0, which forces δ = 0, so the
point is a centre.

*Step 2: lifting through one projection.* Take a periodic orbit Γ of a system with equal growth rates, and its image
`γ = π(Γ)`. If γ were an equilibrium, Γ would lie on one ray, where (*) is a monotone 1-D flow. That is impossible,
so γ is periodic, say with period T in τ-time. Over γ, the return map of (*) is the affine map
`f(s) = e^{−Q} s + b`, with `Q = ∫_0^T q` and `b` depending continuously on the orbit. It has positive slope, so a
point that returns after several turns is already fixed after one; hence Γ comes from a fixed point of f. Now suppose
γ lies in a continuous family of periodic orbits `γ_c`. If `Q ≠ 0` at γ, then f_c has a unique fixed point depending
continuously on c, and these give a family of periodic orbits `Γ_c → Γ`. If `Q = 0`, the fixed point forces `b = 0`,
so f is the identity and the whole cylinder over γ is filled with periodic orbits. Either way, **Γ lies in a continuous
family of periodic orbits and is not isolated.**

*Conclusion.* Let Γ be a periodic orbit of the 4-species web. Project it twice to get a periodic orbit of the planar
system Z. By Step 1 that orbit is in a continuous family. Step 2, applied twice, lifts the family back up, so Γ is
not isolated. Centres: a Hopf point of the 4-species web projects by (b), twice, to a Hopf point of Z, which is a
centre by Step 1. So it is a centre itself. ∎(d)

**Remarks.** (1) The proof of (a)–(c) works for any number of species n ≥ 3: equal growth rates turn an n-species
web into an (n−1)-species web. For n = 3, (b) together with Step 1 is centre mechanism (a) of
`ledger/lv3-tri15-ceiling.md`. (2) The ingredients are classical: the Lotka–Volterra/replicator correspondence and
the absence of limit cycles in planar Lotka–Volterra systems (Hofbauer–Sigmund 1998, Ch. 5 and 7). We record the food-web
consequences for our catalogue and have not searched for this exact statement in the literature. **Novelty is not
claimed.**

## Theorem LV4-C2: symmetric rings have at most one small cycle

**In plain terms.** Put four species in a ring where every species sits in the same position: each one treats its
clockwise neighbour, its anticlockwise neighbour and the species opposite it in the same way. Examples are
four-way intransitive competition (rock–paper–scissors–lizard), a ring of predators each eating the next, or
any mix. Whatever the signs and strengths, **when the coexistence point loses stability by oscillation, it produces
exactly one small cycle, and that cycle is stable.** There is never a hidden unstable cycle and never a sudden jump.
The 3-species ring behaves differently. In May–Leonard-type 3-species rings every Hopf point is a *centre* (centre
mechanism (a) in `ledger/lv3-tri15-ceiling.md`, since equal growth rates hold there). So a fourth species is what turns
the neutral rings into a genuine stable oscillation. The records with 10 to 13 cycles need the symmetry broken.

**Setting.** Rotation symmetry means that A is circulant. Move the symmetric equilibrium to (1,1,1,1) and rescale time
so that `A_ii = 1` (self-limitation). Then `A[i][i+1] = a` (effect of the next species), `A[i][i−1] = b` (the
previous one) and `A[i][i+2] = g` (the opposite one), with indices mod 4 and a, b, g of any sign. The eigenvectors of
a circulant matrix are the Fourier vectors, so `J = −A` has eigenvalues

    −(1 + a + b + g),   −(1 − a − b + g),   −(1 − g) ∓ i (a − b).

The only possible purely imaginary pair is the third one. **The Hopf points are exactly `g = 1`, `a ≠ b`**, with
`ω = |a − b|` and other eigenvalues `−(2 + a + b)` and `−(2 − a − b)`. Both are stable exactly when `|a + b| < 2`.

**Theorem LV4-C2.** At every Hopf point of a symmetric 4-species ring with `a + b ≠ ±2` (the other two eigenvalues
nonzero), the first Lyapunov coefficient satisfies

    sign L1 = sign of   (a + b − 2) · ((a−1)² + (b−1)²) · ((a+1)² + (b+1)²) · (a − b)⁴ / ((a + b − 2)² + 4 (a − b)²).

Every factor except `a + b − 2` is strictly positive when `a ≠ b`. Hence:
- `L1 ≠ 0` at every such Hopf point. It is a weak focus of order exactly 1, so **at most 1 small limit cycle**
  appears under any small perturbation of all 20 parameters, symmetric or not.
- In the transversally stable case `|a + b| < 2`, `L1 < 0`: the Hopf bifurcation is supercritical and the
  cycle is stable.

**Proof.** `ring_cap.py` computes Kuznetsov's quantity `Re c` (with `L1 = Re c / (2ω)`) in exact rational arithmetic
over `Q(a, b)(i)` with `g = 1`, and checks the factorisation above as an identity of polynomials. The eigenvector for
`i(b − a)` is the Fourier vector `(1, i, −1, −i)` (or its conjugate). Re c does not depend on which of the two
conjugate eigenvalues is used. The denominator equals `(a + b − 2)² + 4(a − b)² > 0` for `a ≠ b`. As an independent
check, the sign agrees with the normal-form code `focusn.py`, a different algorithm, at 400 random Hopf points with
a, b in (−5, 5). ∎

*Scope.* This is local: it counts cycles born at the symmetric equilibrium. With `a + b > 2` or `a + b < −2`, a
second mode is already unstable when the pair crosses. The point is then still an order-1 weak focus, but its cycle is
not attracting.

## Numerical cross-checks (`explorer/lv4-limit-cycles/equal_growth.py`, about 30 s)

These do not replace the proof. They guard against a sign or indexing slip.

| check | result |
| --- | --- |
| projection identity in (a), symbolic (sympy) | exact |
| `tri02_order8` lifted by (c) to four competitors, 4-species L1..L8 at 1200 bits | L1..L7 vanish (ratio to L8 below 1e−37); L8 has the 3-species sign (+) |
| `tri10_order8` lifted the same way | L1..L7 vanish (below 5e−37); L8 sign agrees (−) |
| `tri03_order7`, `tri15_order3` lifted | orders 7 and 3, signs agree |
| 5 random (d)-webs at a Hopf point, 300 bits | L1..L4 all below 1e−64 (centres) |
| control: the same webs with the non-selective column broken | L1 of order 0.6 to 18 (ordinary weak foci) |

## How this compares with the lower bounds

| class of 4-species webs | proved cap | best certified |
| --- | --- | --- |
| any growth rates (e.g. `tri02` + top predator) | none | 13 (LV4-12) |
| equal growth rates | equals the 3-species maximum (unknown) | 8 (lift of `tri02_order8`, by (c)) |
| equal growth rates + one non-selective species | **0, globally** | 0 |
| symmetric rings (rotation symmetry, any signs) | **1** (and stable when born from a stable point) | 1 |

## References

- J. Hofbauer, K. Sigmund, *Evolutionary Games and Population Dynamics*, Cambridge (1998): §5.2 (planar
  Lotka–Volterra systems, Dulac function), §7.5 (Lotka–Volterra and replicator equations).
- Y. A. Kuznetsov, *Elements of Applied Bifurcation Theory*, 3rd ed. (2004): §5.1 (centre manifolds) and §3.5 (weak foci).
