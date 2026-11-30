---
problem: Proved caps on limit cycles for 4-species Lotka–Volterra food webs
parent: ledger/lv4-limit-cycles.md
result_id: LV4-C1, LV4-C2 (proposed ids; the 4-species hunt thread owns LV4 numbering)
lean_statement: none
status: proved (LV4-C1 on paper from classical ingredients; LV4-C2 hand proof plus exact n = 4 computation); internal audit PASS at 7323a8d (notes applied)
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
3. **Symmetric rings have at most one small cycle (LV4-C2), for any number of species.** Take species in a ring where
   every species plays the same role, with any mix of competition, predation or mutualism. Every Hopf point is
   either a weak focus of order exactly 1 or a neutral centre. So at most one small cycle appears, and it is stable
   whenever the equilibrium loses stability by oscillation with everything else stable. A closed formula gives the
   sign. In 3-species rings these points are always centres; from 4 species on they produce a real stable cycle.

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
growth rates and order 8. Cyclicity inside the equal-growth class matches too: the parameter map `(A) ↦ (r', A')` is a linear surjection onto 3-species webs and the lift (c) is a local right inverse, so perturbation families correspond, and by (b) so do their small cycles.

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
continuous family of periodic orbits.** At a Hopf point the trace of the Jacobian is 0. Since `F_Z(z*) = 0`, `δ = tr J(z*)`, so δ = 0. H then has a
non-degenerate extremum at z* (det J > 0), so the point is a centre.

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

## Any number of species (LV4-C1 for n ≥ 3)

Nothing in the proofs of (a)–(d) uses the number 4. For n ≥ 3 species, all with the same growth rate ρ:

**(a_n)–(c_n).** The ratios `x_i/x_k` follow an (n−1)-species Lotka–Volterra web, with `r'_i = a_kk − a_ik` and
`a'_ij = a_ij − a_kj`. The weak-focus orders, the signs and the centres are the same. Every (n−1)-species web arises
this way from a web of n competitors with equal growth rates: in (c), replace "3" by "n−1" and take the new species'
row equal to `(K, …, K, a_nn)`. The proofs are word for word the same, because the radial eigenvalue is again −ρ and
`Dπ(p)` again has kernel `span(p)`.

**Corollary 2 (a ladder).** The largest number of small cycles over equal-growth n-species webs equals the largest
over all (n−1)-species webs. So equal growth rates cost exactly one species. In particular, **five competitors with
equal growth rates can carry 13 small cycles**. The certified 4-species record LV4-12 (`tri02_top_order13`) lifts to
five competitors with equal growth rates (all 25 entries positive). Its 5-species L1..L12 vanish to the precision of
the certificate, and L13 has the 4-species sign (−). This is a numerical check of the lift, and (b_n) is what proves the
order is exactly 13.

**(d_n) No limit cycles after enough non-selective species.** Reduce step by step. After using reference species k_1,
the image has equal growth rates exactly when `a_{i k_1}` is the same for all `i ≠ k_1`, that is, when k_1 is
non-selective. In the image, the effect of species m on species i is `a_im − a_{k_1 m}`. So the next image has equal
growth rates when some species k_2 has the same effect on every species other than k_1 and k_2. Its effect on k_1 is
free. Keep going down to 2 species. **If all n growth rates are equal, and there are species k_1, …, k_{n−3} such that
each k_t has the same effect on every species not among k_1, …, k_t, then the n-species web has no limit cycle at all,
and every Hopf point is a centre.** The proof is Steps 1 and 2 of (d), with Step 2 applied n−2 times. For n = 4 this
is (d), which needs one non-selective species. For n = 5 it needs two: one that treats all four others alike, and
another that treats the remaining three alike.

**Remarks.** (1) For n = 3, (b) together with Step 1 is centre mechanism (a) of `ledger/lv3-tri15-ceiling.md`.

(2) **What is known and what is ours.** Statement (a) is not new. It combines two classical facts:
- With equal growth rates, the radial projection `x ↦ x/Σx_i` sends the n-species Lotka–Volterra flow onto the
  replicator equation on the (n−1)-simplex with payoff matrix −A, up to a time change. The growth rate cancels, as in
  our proof of (a). This step is standard. It is used, for example, in the balance-simplex work of Ching and Baigent
  on May–Leonard systems, which relies on identical growth rates.
- Hofbauer's equivalence (J. Hofbauer, *On the occurrence of limit cycles in the Volterra–Lotka equation*, Nonlinear
  Anal. 5 (1981) 1003–1007; Hofbauer–Sigmund 1998, §7.5): the replicator equation with n strategies is orbitally
  equivalent to a Lotka–Volterra system with n−1 species, through the same ratio map `y_i = x_i/x_n`. Adding a
  constant to each column of the payoff matrix does not change the replicator flow, and that freedom is our lift (c).
Composing the two gives (a), with exactly our formulas `r'_i = a_kk − a_ik` and `a'_ij = a_ij − a_kj`.

Step 1 of (d), that planar Lotka–Volterra systems have no limit cycles, is also classical (Hofbauer–Sigmund 1998,
§5.2). Hofbauer's 1981 paper uses the same correspondence to move limit-cycle questions between the replicator and
Lotka–Volterra settings.

What we add is bookkeeping and application, not a new mechanism:
- the weak-focus order and sign are preserved, via the centre-manifold jet argument in (b);
- the realisation by a web of competitors in (c);
- the nested non-selective condition in (d_n);
- the consequences for our catalogue: the "equal growth rates cost exactly one species" ladder, 8 cycles for four
  equal-rate competitors, 13 for five, and the lesson that the 9–13 records need unequal rates if 3-species webs top
  out at 8.

**Novelty is not claimed for (a)–(d).** We have not seen the ladder corollary or (d_n) stated for food webs, but we did
only a brief search.

## Theorem LV4-C2: symmetric rings have at most one small cycle (any number of species)

**In plain terms.** Put n species in a ring where every species sits in the same position: each one treats the
species one step clockwise, two steps clockwise, and so on, exactly as every other species does. Examples are
four-way intransitive competition (rock–paper–scissors–lizard), a ring of predators each eating the next, or any mix.
Whatever the signs and strengths, **when the coexistence point starts to oscillate, exactly one small cycle appears**,
or else a neutral family of cycles. Multiple coexisting small cycles are impossible. If every other mode is still
stable at that moment, the cycle is stable, so there is no hidden unstable cycle and no sudden jump. In 3-species
rings (May–Leonard type) every Hopf point is a *neutral centre*. From 4 species on, a ring gives a genuine stable
oscillation. The 4-species records with 10 to 13 cycles need the symmetry broken.

**Setting.** Rotation symmetry means A is circulant: `A[i][j] = c_{(j−i) mod n}` with real `c_0 … c_{n−1}` of any
signs. The symmetric equilibrium sits at (1,…,1) (lab form `u' = −Au − u∘(Au)`). With `ζ = e^{2πi/n}`, the Fourier
vectors `f_m = (ζ^{jm})_j` are eigenvectors: `A f_m = λ_m f_m` with `λ_m = Σ_j c_j ζ^{jm}`. Because `c` is real,
`λ_{−m}` is the complex conjugate of `λ_m`. The Jacobian `J = −A` has eigenvalues `−λ_m`. A **Hopf point in mode k**
has `Re λ_k = 0`, and we label k so that `λ_k = −iω` with ω > 0. We assume the other modes are hyperbolic:
`Re λ_m ≠ 0` for `m ≢ ±k`.

**Theorem LV4-C2.** At a Hopf point in mode k, Kuznetsov's first Lyapunov coefficient, with `q = f_k`, is

    L1 = − ω · Re λ_{2k} / |λ_{2k} + 2iω|².

1. If `3k ≢ 0 (mod n)`, mode 2k is not the Hopf pair, so `Re λ_{2k} ≠ 0`. Then **L1 ≠ 0, the weak focus has order
   exactly 1, and at most one small cycle** appears under any small perturbation of the system, symmetric or not.
   The sign of L1 is the sign of the real part of the Jacobian eigenvalue in mode 2k. In particular, at a
   transversally stable Hopf point (all other modes stable) **L1 < 0**: the bifurcation is supercritical and the cycle
   is stable.
2. If `3k ≡ 0 (mod n)` (for example n = 3, or n = 6 with k = 2), the point is a **centre**, and L1 = 0 as the
   formula says.

For n = 4, `λ_1 = (c_0 − c_2) + i(c_1 − c_3)` and `λ_2 = c_0 − c_1 + c_2 − c_3`. Take `c_0 = 1`, `c_1 = a` (next
species), `c_3 = b` (previous) and `c_2 = g` (opposite). The Hopf points are then `g = 1`, `a ≠ b`, and
`sign L1 = sign(a + b − 2)`. So L1 < 0 whenever both other eigenvalues `−(2 ± (a + b))` are stable.

**Proof of 1.** Use Kuznetsov's formula (Elements of Applied Bifurcation Theory, (3.20); the system is quadratic, so
the cubic term is absent):

    L1 = (1/2ω) Re ⟨p, −2 B(q, J^{−1} B(q, q̄)) + B(q̄, (2iω − J)^{−1} B(q, q))⟩,
    J q = iω q,   Jᵀ p = −iω p,   ⟨p, q⟩ = p̄ᵀ q = 1,   B(u, v) = −(u ∘ Av + v ∘ Au).

Take `q = f_k`. Then `J q = −λ_k q = iω q`. Since `Aᵀ` is circulant with `Aᵀ f_k = λ_{−k} f_k = iω f_k`, the vector
`p = f_k / n` satisfies `Jᵀ p = −iω p` and `⟨p, q⟩ = 1`. Fourier vectors multiply pointwise as `f_k ∘ f_l = f_{k+l}`,
so

    B(f_k, f_l) = −(λ_k + λ_l) f_{k+l}.

- `B(q, q̄) = −(λ_k + λ_{−k}) f_0 = −2 Re λ_k · f_0 = 0`, so the first term vanishes.
- `B(q, q) = −2λ_k f_{2k}`, and `(2iω − J) f_{2k} = (2iω + λ_{2k}) f_{2k}`. The factor is nonzero because
  `Re λ_{2k} ≠ 0`. So `(2iω − J)^{−1} B(q, q) = −2λ_k f_{2k} / (2iω + λ_{2k})`.
- `B(q̄, f_{2k}) = B(f_{−k}, f_{2k}) = −(λ_{−k} + λ_{2k}) f_k`, and `⟨p, f_k⟩ = 1`.

Hence `⟨…⟩ = 2 λ_k (λ_{2k} + λ_{−k}) / (λ_{2k} + 2iω) = −2iω (λ_{2k} + iω) / (λ_{2k} + 2iω)`. Write
`λ_{2k} = x + iy`. The real part is `−2ω² x / (x² + (y + 2ω)²)`, and dividing by 2ω gives the formula. The
coefficient L1 changes by a positive factor if q is rescaled, so its sign and the order of the focus do not depend on
the normalisation. An order-1 weak focus whose other eigenvalues are hyperbolic has cyclicity 1 under perturbation
by the standard Hopf theorem on the centre manifold. ∎

**Proof of 2.** If `3k ≡ 0` with `k ≢ 0 (mod n)`, then `n/gcd(n,k) = 3`, so `f_k` has period 3. The subspace
`V = {x : x_i = x_{i+3}}` is invariant, because the circulant structure maps period-3 configurations to period-3
configurations. On V the system is a 3-species ring, with circulant entries `c'_m = Σ_{j ≡ m (mod 3)} c_j`, and it
contains the Hopf pair. A 3-species ring has equal growth rates (equal row sums), so its Hopf point is a centre by
centre mechanism (a) of `ledger/lv3-tri15-ceiling.md` (this is LV4-C1 with n = 3). Its third eigenvalue is
`−λ_0 ≠ 0`, by hyperbolicity. The centre manifold of the 3-species ring lies in V, is tangent to the n-species
centre eigenspace, is locally invariant, and is filled with periodic orbits. Small bounded orbits lie on every centre
manifold (Kuznetsov 2004, §5.1), so these periodic orbits lie on any centre manifold W^c of the n-species point, which
therefore coincides near the point with the 3-ring's manifold. So the n-species point is a centre. ∎

**Checks** (`ring_cap.py`, about 25 s; they do not replace the proof):
- n = 4: an independent exact computation over `Q(a, b)(i)` with the general code `exact_l1n.py`, which uses
  adjugate eigenvectors rather than Fourier vectors, gives
  `Re c ∝ (a + b − 2)((a−1)² + (b−1)²)((a+1)² + (b+1)²)(a − b)⁴ / ((a + b − 2)² + 4(a − b)²)`. The extra factors are
  positive and come from that code's eigenvector scaling. The sign agrees with `focusn.py` at 400 random points.
- n = 5, 6, 7, 8: the sign from `focusn.py` (a different algorithm: normal form on the centre manifold) equals
  `−sign Re λ_{2k}` at 150 random Hopf points each.
- n = 6, k = 2 (centre case): L1, L2, L3 are below 1e−87 at 300 bits, for 5 random rings.

*Scope.* This is local: it counts cycles born at the symmetric equilibrium. Cycles far from it, and other equilibria,
are not covered.

## Numerical cross-checks (`explorer/lv4-limit-cycles/equal_growth.py`, about 30 s; needs python-flint, mpmath, sympy)

These do not replace the proof. They guard against a sign or indexing slip.

| check | result |
| --- | --- |
| projection identity in (a), symbolic (sympy) | exact |
| `tri02_order8` lifted by (c) to four competitors, 4-species L1..L8 at 1200 bits | L1..L7 vanish (ratio to L8 below 1e−37); L8 has the 3-species sign (+) |
| `tri10_order8` lifted the same way | L1..L7 vanish (below 5e−37); L8 sign agrees (−) |
| `tri03_order7`, `tri15_order3` lifted | orders 7 and 3, signs agree |
| 4-species `tri02_top1_order8` and record `tri02_top_order13` (LV4-12) lifted to five competitors with equal growth rates, 1200 bits | orders 8 and 13; signs agree |
| 5 random (d)-webs at a Hopf point, 300 bits | L1..L4 all below 1e−64 (centres) |
| control: the same webs with the non-selective column broken | L1 of order 0.6 to 18 (ordinary weak foci) |

## How this compares with the lower bounds

| class of 4-species webs | proved cap | best certified |
| --- | --- | --- |
| any growth rates (e.g. `tri02` + top predator) | none | 13 (LV4-12) |
| equal growth rates | equals the 3-species maximum (unknown) | 8 (lift of `tri02_order8`, by (c)) |
| 5 species, equal growth rates | equals the 4-species maximum (unknown) | 13 (lift of LV4-12) |
| equal growth rates + one non-selective species | **0, globally** | 0 |
| symmetric rings of any size (rotation symmetry, any signs) | **1** (stable when born from a stable point) | 1 |

## References

- J. Hofbauer, K. Sigmund, *Evolutionary Games and Population Dynamics*, Cambridge (1998): §5.2 (planar
  Lotka–Volterra systems, Dulac function), §7.5 (Lotka–Volterra and replicator equations).
- Y. A. Kuznetsov, *Elements of Applied Bifurcation Theory*, 3rd ed. (2004): §5.1 (centre manifolds) and §3.5 (weak foci).
