# Limit cycles in 4-species Lotka–Volterra food webs

The 3-species map ([`ledger/lv3-limit-cycles.md`](../../ledger/lv3-limit-cycles.md)) gives, for every way three
species can interact, the most small boom–bust cycles (limit cycles) we can certify around one coexistence point.
The best is 8. Here we add a **fourth species** to the richest modules and ask whether the extra links let a single
coexistence point carry **more than 8** small cycles. Results and status: [`ledger/lv4-limit-cycles.md`](../../ledger/lv4-limit-cycles.md).

Four-species Lotka–Volterra systems can be chaotic, so we keep the question **local**: small cycles born at one
interior equilibrium (Hopf cyclicity), counted through the weak-focus order. All counts are lower bounds.

## The model

As in the 3-species code, the coexistence point is moved to (1, 1, 1, 1):

    x_i' = -x_i * sum_j A[i][j] * (x_j - 1),     i = 1..4

`A[i][j] > 0`: species j lowers species i's growth (competition, or j eats i). `A[i][j] < 0`: j raises it (i eats j, or
mutualism). Zero: no direct link. Growth rates are the row sums of `A`.

## The math, briefly

Let `c_k` be the sum of the k×k principal minors of `A`, so the Jacobian `-A` has characteristic polynomial
`λ^4 + c1 λ^3 + c2 λ^2 + c3 λ + c4`. It has a pair `±iω` exactly when

    H = c1 c2 c3 − c3^2 − c1^2 c4 = 0,    ω^2 = c3 / c1 > 0.

`H` is the Hurwitz determinant Δ3, and by Orlando's formula `H = Π_{i<j} (λ_i + λ_j)` over the eigenvalues of `-A`.
With eigenvalues `a ± iω, μ1, μ2` this reads `H = 2a · (μ1 + μ2) · |a + iω + μ1|^2 · |a + iω + μ2|^2` when `μ1, μ2` are
real, and the same with the last two factors replaced by a positive product when they are a complex pair. At `a = 0`,
`μ1 + μ2 = −c1` and `μ1 μ2 = c4 / ω^2`. So if `c1 ≠ 0` and `c4 ≠ 0`, the other two eigenvalues are off the imaginary
axis (the centre manifold is 2-dimensional), and `H = a · G` with `G ≠ 0` near the point, which lets `H` stand in for the
real part `a` in the rank condition, exactly as `D − S·T` does for three species.

`focusn.py` computes the Poincaré–Dulac normal form on the centre manifold, `r' = L1 r^3 + L2 r^5 + …` (time scaled so
ω = 1), for any number of species. A **weak focus of order k** (L1 = … = L(k−1) = 0, L_k ≠ 0) at which the map from the
entries of `A` to `(H, L1, …, L(k−1))` has rank k gives **k small limit cycles** for nearby parameters with the same
sign pattern (Bautin/Hopf unfolding on the centre manifold). Cycles found this way are attracting within the centre
manifold or repelling, as usual; whether they are also stable in the full 4-species system depends on the other two
eigenvalues (`cert4.py` reports whether both are stable: `c1 > 0` and `c4 > 0`).

Parameter count: 16 entries minus 1 (time scale) leaves 15 for a fully linked 4-species web, so up to 14 conditions
L1..L14 could in principle be imposed (versus 7 for three species). Webs with fewer links have fewer parameters.

## Files

| File | What it does |
| --- | --- |
| `focusn.py` | Focus quantities L1..Lm for n species (generic number type: complex, Arb balls, dual numbers) |
| `selftest4.py` | n = 3 agrees with `../lv3-limit-cycles/focus.py`; n = 4 with a decoupled 4th species reproduces the 3-species values |
| `check_l1.py` | Independent check of L1 for coupled 4-species points against Kuznetsov's formula (agreement to 1e-11 or better) |
| `search4.py` | Starts from a certified 3-species weak focus, adds species 4 with weak links of chosen signs, grows the links along the order-k set, then tries to raise the order by continuation. Resumable `--log` |
| `mkcand4.py` | Turns a search record into a certificate candidate |
| `cert4.py` | **Rigorous** certificate (python-flint/Arb): Krawczyk test on `(H, L1..L(k−1))` in k unknown entries with dual-number derivatives; checks on the whole box `ω^2 > 0`, `c1 ≠ 0`, `c4 ≠ 0`, every sign, and `L_k ≠ 0` |
| `certs/` | Certificate inputs |
| `logs/` | Search logs |

## Reproduce

    pip install python-flint mpmath numpy scipy
    python3 selftest4.py              # SELFTEST PASS
    python3 check_l1.py
    python3 cert4.py certs/<file>.json --rad 40 --prec 900

## Prime oscillating webs (`primes4.py`, claim LV4-P1)

A web is *prime* if it can oscillate but no 3-species sub-web and no web with one link fewer can.
`python3 primes4.py --recert --prove` lists the 6 four-species patterns that are not provably calm while every
3-species sub-web is (all square loops), re-certifies the order-2 weak foci of the three with a negative loop sign
product (`certs/primes/`), and gives an exact AM-GM certificate that the Hurwitz quantity H stays positive for the
three with a positive loop product (no Hopf point for any magnitudes).

## 5-species primes (`primes5.py`, `cert5.py`, claim LV4-P3)

`cert5.py` certifies a Hopf point of a 5-species web: a Krawczyk box for Re p(iw) = Im p(iw)/w = 0 in one entry and
w^2 (transversal crossing), the other three eigenvalues off the axis (and Hurwitz-stable), and L1 != 0.
`primes5.py` enumerates the 26 candidate webs, re-certifies `certs/primes5/`, and tests link-minimality (20 primes).

## Equal growth rates (`equal_growth.py`, claim LV4-C1)

Cross-checks for the proved statements in `ledger/lv4-cycle-caps.md`: with equal growth rates a 4-species web
projects onto a 3-species web with the same weak-focus order, and with one non-selective species it has no limit
cycles. `python3 equal_growth.py` (about 30 s) checks the projection identity symbolically, lifts certified
3-species weak foci (orders 3, 7, 8, 8) to four competitors with equal growth rates and recomputes their order at
1200 bits, and checks that random webs with a non-selective species have L1..L4 = 0 at a Hopf point.

## Symmetric rings (`ring_cap.py`, `exact_l1n.py`, claim LV4-C2)

`exact_l1n.py` computes the first Lyapunov coefficient of an n-species web exactly (Kuznetsov's formula over
`Q(params)(i ω)`, reusing `exact_focus.Field`). `ring_cap.py` applies it to 4-species rings with rotation symmetry and
checks the factorised formula for `sign L1`, plus agreement with `focusn.py` at 400 random points (a few seconds).
