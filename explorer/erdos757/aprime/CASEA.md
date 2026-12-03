# Case (A): circuit facts, a base-cell negative, and a local-search conjecture (notes 757-HC1)

Status: three short hand proofs (section 1, **unaudited until the in-house audit signs off**), one negative
computational result (section 2), and one new conjecture with exhaustive evidence on the circuits tested (section 3).
**Nothing here proves case (A), F3, T\* or A′.** The point of section 3 is to propose a *global* route for (A): one
statement about every near-cubic circuit at once, instead of more case checks.

## 0. Setting

Case (A) of `CONJB.md` Theorem I, in the circuit form of the idea seat's on-call 42
(`/notes/erdos757-review-2026-11-30/oncall-42-caseA-circuit.md` in the project files; summarised here so this file
stands alone).

- Z is a linear 3-graph on n = 9k + 2 points with m = n − 1 = 9k + 1 edges. Every point has degree 3 except three
  points (the *doors*) of degree 2. Z is a circuit of the count matroid: every proper point set S has
  e[S] ≤ |S| − 2. Z is F₇-free and Q8-free.
- Slack is s = 3n + m − 9τ = 4n − 1 − 9τ ≡ 7 (mod 9). Case (A) is exactly s(Z) = −2, i.e. τ(Z) = 4k + 1. Case (A) is
  empty iff every such Z has τ(Z) ≤ 4k (slack 7).
- Standing hypothesis, as in `CONJB.md` (S1): T\* holds for every member of Q with fewer points than the smallest T\*
  counterexample H. The F3 counterexample L (and so Z, with n(Z) = n(L)) comes from `STRUCTURE.md` (iii) or (iv):
  (iii) gives n(L) ≤ n(H) − 3, (iv) only n(L) ≤ n(H) − 1. So T\* may always be used on members of Q with at most
  n(Z) points (enough for 1.1 and 1.4), and on members with up to n(Z) + 2 points only in the leaf case (iii).
  Item 1.2 uses n(Z) + 1 points; it is a negative remark and nothing depends on it.
- Known: (A) is empty at 11 and 20 points (`CONJB.md`, data). So a counterexample has k ≥ 3, n ≥ 29.

A *counterexample* below means a Z as above with τ(Z) = 4k + 1.

## 1. Small proved facts

**1.1 Criticality.** For every edge g, Z − g is in Q (a proper sub-structure of a circuit is sparse; F₇/Q8-freeness is
inherited), connected, and not a block, so T\* gives s(Z − g) ≥ 1, i.e. τ(Z − g) ≤ 4k.
- Hence: if some edge g is *non-critical* (τ(Z − g) = τ(Z)), then τ(Z) ≤ 4k.
- In a counterexample every edge is critical, every point lies in a minimum transversal, and Z − v has slack
  4 − d(v) for every point v (Lemma V of `CONJB.md`).
- The converse fails in principle: τ(Z) = 4k with every edge critical (Z − g at slack 15) is not excluded by this.

**1.2 Splitting a point gives nothing.** Let v have degree 3 with edges A₁, A₂, A₃. Replace v by two new points:
v′ on A₁, A₂ and v″ on A₃ (so v″ is a leaf). Call the result Y.
- Y is in Q. *Sparsity:* a point set S of Y maps to a point set S′ of Z (merge v′, v″ back to v) with
  e_Y[S] ≤ e_Z[S′], and |S′| = |S| − 1 exactly when both v′, v″ ∈ S. If S′ ≠ V(Z) this gives e_Y[S] ≤ |S| − 2 in every
  case. If S′ = V(Z) and S contains both halves, then S = V(Y) and e = n − 1 = |V(Y)| − 2. If S′ = V(Z) but S misses one
  half, then S misses an edge, so e_Y[S] ≤ m − 1 = |S| − 2. *Linearity* is clear. *F₇, Q8:* a copy in Y using both
  halves merges to 6 points with 5 edges (F₇) or 7 points with 6 edges (Q8) in Z, a proper set violating sparsity; a
  copy using at most one half is a copy in Z.
- τ(Y) ≥ τ(Z) (map v′, v″ to v), so s(Y) ≤ s(Z) + 3 = 1, and T\* gives s(Y) ≥ 1.
- So in a counterexample every such split is a slack-1 member of Q with a leaf. No contradiction. (A guessed
  strengthening "a leaf whose two neighbours have degree 3 forces slack ≥ 2" is **false**: 19 slack-1 Q8-free classes
  at 12 points have such a leaf, e.g. (0,5,6) (1,2,3) (1,4,11) (2,9,11) (3,10,11) (4,7,8) (5,7,9) (5,8,10) (6,7,10)
  (6,8,9), leaf 0. Data from `../tight/results/near_tight_classes.log.gz`.)

**1.3 Deletion inequality.** For a point set U let i(U) = τ_U(Z) − τ(Z), where τ_U is the least size of a transversal
containing U. Let c(U) = Σ over edges e of (|e ∩ U| − 1)⁺, plus the number of doors in U. Then Z − U has
3(n − |U|) + (m − 3|U| + c(U)) weight, τ(Z − U) ≥ τ_U(Z) − |U|, and

    s(Z − U) ≤ s(Z) + 3|U| + c(U) − 9 i(U).

With T\* (s(Z − U) ≥ number of non-block components) this caps i(U). Two remarks:
- Pure "delete U, add new edges F" moves can never contradict T\* in a near-cubic Z: the weight lost is
  3|U| + e(U) ≤ 6|U|, while the transversal can drop by |U| (worth 9|U|).
- A transversal containing U can trade U for any ρ(U) points of U that meet every edge meeting U, so
  i(U) ≥ |U| − ρ(U). Combined with the inequality this only reproduces the plain deletion bound
  τ(Z) ≤ ρ(U) + τ(Z − U) with T\* on Z − U; there is no extra gain in it.

**1.4 Lemma TRIPLE-T.** In a counterexample, let U be three points of degree 3 that do not form a *triangle*
(pairwise co-edged by three different edges, c(U) = 3). Then some minimum transversal of Z contains U.

*Proof.* Off triangles c(U) ≤ 2. If i(U) ≥ 1, 1.3 gives s(Z − U) ≤ −2 + 9 + c(U) − 9 ≤ 0. Z − U is in Q and smaller, so
by T\* it is a union of 14-point blocks with s = 0, which forces c(U) = 2. Then Z − U has 9k − 1 points and
m − (9 − 2) = 9k − 6 edges, while b blocks have 14b points and 12b edges: 12(9k − 1) = 14(9k − 6) gives k = 4, and
14 does not divide 35. So this cannot happen. ∎ (The sharpening, from "or a union of blocks" to no second exception,
is the auditor's, PR 4008 review.)

(This extends on-call 42 §3, which had it for pairwise non-adjacent pairs and triples. The exception list was
checked by the idea seat.)

## 2. Negative: the base cell (28,25,12) is out of reach for the cell25 engine

For a degree-3 point v of a 29-point counterexample, Z − v is automatically in Q and T\* pins τ(Z − v) = 12, so
Z − v lies in cell(28,25,12) with maximum degree 3. Enumerating that cell and re-adding v (as `conjb_caseA.py` did at
20 points from cell (19,16,8)) would settle (A) at 29 points.

We ran `../cell25/engine.py 28 25 12 3` (the I11-window recursion, nauty 2.8.8, 4 cores). It completed about 200
small cells, then reached the intermediate cell (25,16,9,3) (I11-slack 8): 485,000 inputs, and after roughly
40 minutes the four `ext` workers had written more than 5 GB of labelled hits for that one cell, with more cells of the
same kind to follow. We stopped it. The recursion window grows by 2 at each deletion step, and at 25–27 points that is
too wide. The base cell needs a different method (for example a recursion that uses T\* and Q8-freeness as guards
instead of I11, or a direct structured search for near-cubic circuits). Nothing was concluded about the cell.

## 3. A global route: the local-search conjecture LOC

### 3.1 Star account, recalled

For a set I of pairwise non-adjacent degree-3 points of Z, let R = the edges avoiding I, and δ(I) = |R| − 2ν, where ν
is a maximum matching of the intersection graph of R (two edges adjacent when they share a point). Using I as centres
of 3-stars, matched pairs as 2-stars and unmatched edges as 1-stars gives a transversal of size
(m − |I| + δ(I))/2, and τ(Z) is the minimum of this over all I (`STARS.md`, exact since Δ ≤ 3). Put

    val(I) = |I| − δ(I).

Then **τ(Z) ≤ 4k ⟺ some I has val(I) ≥ k + 1.** (On-call 42 §2.)

### 3.2 The conjecture

**LOC(r, a).** Let Z be as in section 0 (any k ≥ 2, any τ). Call I a *local optimum* if no I′ obtained from I by
removing at most r points and then adding at most a points (I′ still pairwise non-adjacent) has
(val(I′), |I′|) > (val(I), |I|) lexicographically. Then every local optimum has val(I) ≥ k + 1.

LOC for any fixed (r, a) implies (A) is empty: a global optimum of (val, |I|) is a local optimum. It says more: the
landscape of val has no bad local optima, so the proof can be a *local exchange argument* (choose I optimal, assume
val(I) ≤ k, exhibit an improving swap) plus a *counting step* that uses sparsity. That is the semi-local optimisation
of Duh and Fürer for 3-set cover (STOC 1997), compared here with the uniform fractional cover (1/3 on every point,
total n/3) instead of with an integral optimum: the target 4k ≈ (4/3)(n/3) is exactly their ratio.

The lexicographic tie-break matters: with val alone, a single point with a perfectly matchable remainder is a local
optimum (val = 1) on every circuit tested, because adding a point leaves val unchanged.

### 3.3 Evidence (exhaustive per circuit: every independent set I is listed and tested)

Script `casea_loc.py` (self-test: the 11-point example below). Circuits from `casea_gen.py` (random near-cubic
F₇/Q8-free linear circuits via `conjb_caseA_anneal.random_start`) and the 224 extremal 20-point circuits of the
annealing run (τ = 4k). Log: `results/casea/casea_loc.log`.

| n (k) | circuits | best val − (k+1) | LOC(1,1) bad | LOC(2,2) bad |
|---|---|---|---|---|
| 11 (1) | 300 random | 0 on all (τ = 4 always) | 17 | 0 |
| 20 (2) | 224 extremal (τ = 8) | 0 on all | 0 | 0 |
| 20 (2) | 150 random | 0 on 17, 2 on 133 | 0 | 0 |
| 29 (3) | 20 random | 2 on 9, 4 on 11 | 0 | 0 |
| 38 (4) | 10 random | 4 on all | 0 | – |

Facts behind the table:
- **Small-size failure.** At 11 points LOC(1,1), LOC(1,2) and LOC(2,1) fail, e.g. on
  (0,1,3) (0,2,5) (0,6,7) (1,4,5) (1,8,10) (2,4,7) (2,6,9) (3,4,10) (3,7,8) (5,9,10) with I = {3,5}, val 0 < 2,
  while LOC(2,2) holds there. So the move size needed may be 2-for-2, and k = 1 is special (the allowed deficiency
  below is negative there).
- **F₇ matters.** A 20-point near-cubic linear circuit *containing* F₇ (`results/casea/circ20_f7_planted.txt`,
  τ = 8 = 4k) has LOC(1,1)-local optima with val 1 < 3, e.g. I = {4, 10, 17, 18}. So LOC(1,1) is false without
  F₇-freeness even when τ ≤ 4k; the hypotheses are doing real work. (LOC(2,2) holds on that circuit.)
- **Random near-cubic linear 3-graphs** at 20 points (400 samples) were all circuits and all F₇/Q8-free, so random
  sampling says nothing about the hypotheses. Planting Q8, F₇, the Pappus 9₃ or the Möbius–Kantor 8₃ gives the
  checks above; Möbius–Kantor plants (non-circuits containing Q8) have τ up to 4k + 1 and bad local optima, as they
  must.
- **Adversarial search** (`casea_loc_anneal.py`, first version run from the scratch area with the same objective):
  two 8,000-step runs at 20 points (seeds 1, 2) reached extremal circuits (best val = k + 1) but never a bad
  LOC(1,1)-local optimum. Two 1,500-step runs at 29 points are still going; so far they only reach circuits with
  best val = k + 3 (τ ≤ 11), like the τ-annealing of `conjb_caseA_anneal.py`. **Caveat:** we have no 29-point
  circuit with τ = 12 = 4k, so beyond 20 points LOC has only been tested on circuits with room to spare. The real test
  set is the 224 extremal 20-point circuits. Both 29-point runs ended (best val = k + 3, no bad local optimum).
- **No hard 29-point circuit found (data, not a proof).** Two further τ-annealing runs of `conjb_caseA_anneal.py` at 29
  points (seeds 11, 12, 150,000 steps) stayed at τ = 11 after more than 20,000 steps each. Gluing an extremal 20-point
  circuit minus a degree-3 point to an 11-point circuit minus a door, plus 4 new crossing edges (`casea_glue29.py`,
  `results/casea/casea_glue29_s1.log`), gave 2,934 valid circuits, all with τ ≤ 11. So case (A) at 29 points would need
  τ = 13 where nothing we can reach exceeds 11.

**Correction (757-71, Dec 3): LOC(1,1) is FALSE from 38 points.** The idea tournament (PR 4584,
`tournament/seat-scripts/b/`) found F₇/Q8-free near-cubic circuits on 38 and 56 points with a maximal hub set of
size h = 2.5k, an all-loner remainder and val = k − 1, which no (1,1) move improves. `casea_loc.py` confirms this
exhaustively on the three 38-point ones (`results/casea/casea_loc_bad38.txt`, log `results/casea/casea_loc_bad38.log`:
3 of 3 circuits have a bad LOC(1,1)-local optimum, e.g. I = {0, …, 9}, val 3 < 5). The 56-point cases were checked by
the tournament's critic only (our exhaustive run ran out of memory). A (2,0) move improves each, so LOC(2,2) is not
refuted. Consequence for §3.5–3.6: rule R1 plus single swaps cannot close the window; the "0 bad" entries in the table
above are for random and extremal circuits only, not adversarial ones.

### 3.4 What a proof of LOC needs (plan, not done)

Fix I optimal for (val, |I|) and let D, A, C be the Gallai–Edmonds decomposition of the intersection graph G of R, so
δ = c(D) − |A| with c(D) the number of (odd, factor-critical) components of G[D].
- *Add move:* adding a free degree-3 point v (no I-neighbour) must lower val, so δ rises by 3: all three edges at v are
  covered by every maximum matching, in sequence.
- *Remove move:* putting u ∈ I back (its three edges return to R) must not lower δ by 3.
- *Swap move:* for v whose only I-neighbour is u, replacing u by v must not lower δ.
- *Counting:* m = 3|I| + |A| + |C| + Σ|K| over D-components K, and val ≤ k means c(D) ≥ |I| + |A| − k. Sparsity of the
  point set spanned by a D-component K forces at least 6 − (doors) incidences leaving it, all through A-edges or
  centre edges (on-call 42 §4 has this count for bridge pieces).
- The missing step is the exchange rule: show that when c(D) is that large, some ≤ 2-for-≤ 2 swap of centres next to a
  small D-component lowers δ. The statistics of local optima at 20 and 29 points (D-components of size 1 to 13, A often
  non-empty, many optima non-maximal) say the rule cannot be a single local picture; it has to be a counting
  (discharging) argument over all D-components at once.

### 3.5 Step-3 pieces: rule R1, Lemma COUNT, parity, and the window left open (notes 757-HC2)

Hand proofs below; data labelled as data. Setting: Z as in section 0, I a set of pairwise non-adjacent degree-3 points
("hubs"), h = |I|, R = edges avoiding I, G = intersection graph of R. A *loner* is an isolated vertex of G: an
R-edge e such that every other edge at each point of e contains a hub. For a non-hub point p let t(p) be the number
of edges at p that contain a hub. Since no edge contains two hubs, the sum of t(p) over non-hubs is 6h.

**Parity (proved).** The star transversal has size |I| + |R| − ν, an integer, and equals (m − val)/2. So
val ≡ m = 9k + 1 ≡ k + 1 (mod 2), and val ≤ k already forces val ≤ k − 1.

**Rule R1 (proved).** Remove a hub x. Its three edges join R, pairwise adjacent in G, so with I′ = I − x,
δ(I′) = δ(I) + 3 − 2(ν′ − ν) and val(I′) = val(I) − 4 + 2(ν′ − ν), with ν′ − ν ≤ 3. If the three edges at x have
distinct representatives among the loners they meet, a maximum matching of G (which misses every loner) extends by
three pairs. So ν′ = ν + 3 and val rises by 2. If ν′ = ν + 2, val is unchanged and |I| drops (not an improvement).

**Lemma COUNT (proved).** Let I be maximal and let s be the number of loners. Then 3s ≤ 7h − n + 3.
*Proof.* Two loners share no point (they would be adjacent in G), so they cover 3s points. A loner point p has
t(p) = deg(p) − 1, which is 2, or 1 at a door. Maximality gives t ≥ 1 at every degree-3 non-hub. Let d be the number
of doors on loners. Summing t: 6h ≥ (6s − d) + (n − h − 3s − (3 − d)) = 3s + n − h − 3. ∎

**Where R1 can fail (proved).** Let a_x be the number of the six neighbours of hub x that lie on loners. A hub edge
meets a loner in at most one point (linearity), so it meets at most 2 loners, and two edges at x meet the same loner
at different points. Hall's condition for R1 at x fails only if (i) one edge at x meets no loner, or (ii) two edges
meet only the same loner, both giving a_x ≤ 4, or (iii) all three edges meet at most 2 loners L1, L2 in total. So
**a hub with a_x ≥ 5 satisfies R1 unless its loner neighbours lie on just two loners.** In case (iii) with a_x = 6,
x together with L1 and L2 is 7 points spanning 5 edges (L1 and L2 are disjoint, and each hub edge meets each of them once).
That is exactly the F₇ template (pencil at x with two transversals: 012, 034, 056, 135, 246), and Z is F₇-free, so
**a hub with a_x = 6 always satisfies R1**; only a_x = 5 can meet pattern (iii). (Strengthening from the audit.) The sum of a_x over hubs is 6s − d.

**The window (proved bounds, open case).** Call I *all-loner* if the Gallai–Edmonds set A is empty and every
D-component is a loner. Then δ = s. If such an I is bad, parity gives s ≥ h − k + 1. With COUNT this gives
h ≥ (6k + 2)/4, and s ≤ |R| = 9k + 1 − 3h gives h ≤ 2.5k. Averaging produces a hub with a_x ≥ 5 when
6s − d > 4h, and a hub with a_x = 6 (so R1, unconditionally) when 6s − d > 5h. So R1 is forced (up to pattern (iii)
with a_x = 5) except in the **window**

    (6k + 2)/4 ≤ h ≤ 2.5k,   h − k + 1 ≤ s ≤ (4h + d)/6.

Counting with t-profiles cannot close the window. The bound t ≤ 3 gives nothing beyond h ≤ 2.5k, and sparsity on
I ∪ (loner points) ∪ (the other points of loner-meeting hub edges) gives only a bound weaker than the trivial ones. Closing it needs
local optimality under swaps, or a structural fact about how the loner–hub incidences can spread.

**Data** (`casea_window.py`, random maximal I; logs `results/casea/casea_window_{20,29,38}.log`):

| n | distinct maximal I | bad | bad, not all-loner | all-loner (h, s) | in window | R1 applies at some hub |
|---|---|---|---|---|---|---|
| 20 (224 extremal) | 15,052 | 796 | 670 | 121 × (5, 4), 5 × (4, 3) | 5 | all 126 |
| 29 (20 random) | 10,242 | 134 | 131 | 3 × (7, 5) | 2 | all 3 |
| 38 (10 random) | 31,524 | 119 | 116 | 3 × (10, 7) | 2 | all 3 |

Every bad all-loner I has val = k − 1 exactly, R1 applies at some hub in every one, and pattern (iii) (with a_x = 5) never occurs.
The window cases at 20 points need at least 2 doors on loners. **Caveat:** most bad maximal I are *not* all-loner
(A non-empty or larger D-components), so this section covers a minority of the bad sets. Section 3.4's general
exchange rule is still the main missing step.

**Size of the search space (data, Knuth estimator, `casea_knuth.py`).** Random probes of a generation tree that
produces each labelled near-cubic linear circuit exactly once (`results/casea/casea_knuth_{20,29}.log`, 20,000
probes) estimate about 3 × 10¹² unlabelled F₇/Q8-free near-cubic circuits at 20 points and about 10²⁴ at 29 points
(two seeds: 5.9 and 8.8 × 10²³). These are estimates with heavy-tailed error, but they show that listing circuits at
29 points is out of reach whatever the chunking. Issue #4020 needs structure, not enumeration.

### 3.6 All Gallai–Edmonds shapes: Lemma GCOUNT, generalised R1, the swap criterion (notes 757-HC3)

Hand proofs, unaudited until this section's audit; data labelled as data. Notation of §3.4 and §3.5. I is maximal,
G has D-components K (odd, factor-critical), c of them, and δ = c − |A|. For a component K let P_K be its points and
cyc_K = 2|K| + 1 − |P_K| (the cycle rank of its point–edge incidence graph). Call K *sparse* if cyc_K ≤ (|K| − 1)/2.
Single edges and tree-like components are sparse.

**Lemma GCOUNT (proved).** 7h − n + 3 ≥ Σ_K (|K| + 2 − 2 cyc_K) − 3|A|. In particular, if every D-component is
sparse, then 3δ ≤ 7h − n + 3.
*Proof.* Distinct D-components share no point (they would be adjacent in G). An R-edge at a point of P_K is
adjacent to K, so it lies in K or in A (Gallai–Edmonds: no D–C adjacency). Let a_K be the number of incidences
between A-edges and points of P_K. Since each A-edge has 3 points, Σ a_K ≤ 3|A|. At p ∈ P_K, t(p) = deg(p) minus
the K-edges at p minus the A-edges at p, so the hub slots on P_K total 3|P_K| − d_K − 3|K| − a_K, where d_K counts
doors in P_K. Every other non-hub point has t ≥ 1 except doors (maximality). Summing to 6h gives the inequality,
using 2|P_K| − 3|K| = |K| + 2 − 2 cyc_K. If cyc_K ≤ (|K| − 1)/2, each term is at least 3. ∎
So the window of §3.5 ((6k + 2)/4 ≤ h ≤ 2.5k for a bad I) holds for **every** shape with sparse components, not only
all-loner shapes.

**Generalised R1 (proved sufficient condition).** Suppose hub x's three edges are adjacent to three distinct
D-components K1, K2, K3, and A can be matched into the other components (Hall's condition in the bipartite graph
between A and the components other than K1, K2, K3). Then some maximum matching of G leaves each Ki unsaturated, and
its exposed vertex can be chosen adjacent to x's i-th edge (Ki is factor-critical). Removing x then gives
ν′ = ν + 3, so val rises by 2 (§3.5, rule R1).

**Swap criterion (proved).** Let I be maximal and swap a hub x for a degree-3 non-hub y whose only hub neighbour
is x (maximality forces this). Let f be their common edge, g1, g2 the other edges at y (in R), and e1, e2 the other
edges at x. Then |I| is unchanged, R′ = R − g1 − g2 + e1 + e2 and val′ − val = 2(ν′ − ν). With H = G − g1 − g2,
and using ν(H + v) = ν(H) + 1 iff v has a neighbour in D(H), the swap improves iff either ν(H) = ν (sufficient because e1 and e2 share x, so they are adjacent in the new G and
matching them to each other already gives ν′ ≥ ν + 1), or ν(H) = ν − 1
and in some order e1 has a neighbour in D(H) and e2 has a neighbour in D(H + e1).

**Data** (`casea_gr1.py`; logs `results/casea/casea_gr1_{20,29,38}.log`; random maximal I):

| n | maximal I | bad, sparse | of which a generalised-R1 hub exists | bad, not sparse | of these fixed only by a swap |
|---|---|---|---|---|---|
| 20 (224 extremal) | 12,655 | 678 | all 678 | 19 | 10 |
| 29 (20 random) | 9,661 | 130 | all 130 | 0 | 0 |
| 38 (10 random) | 22,469 | 93 | all 93 | 0 | 0 |

GCOUNT's inequality holds on every sampled I with sparse components (the script asserts it). It fails only on 10
maximal I at 20 points with a dense component, which is where the proof predicts a deficit. **Reading (evidence,
not proof):** in the bad sets, dropping one hub is the move that matters. Swaps are needed only when a
D-component is dense.

**What is still open.** Averaging cannot force a generalised-R1 hub in the window. Let a_x be the number of x's
neighbours on component points. The hand bounds are Σ a_x ≥ 6δ + 3|A| − 3 (from sparse components) and
Σ a_x ≥ 9h − 3n + 3Σ|P_K| (from t ≤ 3). Each of them gives Σ a_x > 4h only outside the window. So a proof needs a
structural step, for example showing that a hub whose edges all meet components but fails Hall forces an F₇ or a
too-dense set. That step is the same kind of statement as the a_x = 6 case of §3.5, where the trap was the F₇
template.

## Files

- `casea_loc.py` (exhaustive LOC(r, a) check, `--selftest`), `casea_gen.py` (random circuits),
  `casea_loc_anneal.py` (adversarial search).
- `casea_gr1.py` (section 3.6 data; asserts GCOUNT on sparse shapes).
- `casea_window.py` (section 3.5 data; asserts PARITY and COUNT on every sampled I), `casea_knuth.py` (size estimate).
- `results/casea/`: the circuit files used, `casea_loc.log`, `casea_window_*.log`, `casea_knuth_*.log`.
