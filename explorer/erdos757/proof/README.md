# Erdős #757: proof attempt for Conjecture A (`9τ ≤ 3n + m`)

Proof-lead notes for the 3-day burst (started 2026-11-29). Conjecture A is card 1 of `../IDEAS.md`;
together with our Lean `c ≤ 5/9` it would give **`c = 5/9` exactly**. Nothing here is a proof of A.
Each lemma below is marked **proved** (paper proof given here, not yet audited or in Lean) or **idea**.

Notation: `H` a 3-uniform hypergraph, `n` vertices, `m` edges, `τ` its transversal number,
`d(v)` the degree, `e(Y)` the number of edges that meet a vertex set `Y`, `H − Y` the induced
hypergraph on `V ∖ Y` (edges meeting `Y` are removed).

## 1. The class we work in

Class **C**: linear, `F₇`-free, and sparse (`e[S] ≤ |S| − 2` for every vertex set `S` with `|S| ≥ 2`,
where `e[S]` counts edges inside `S`). The progression hypergraph of every (4,5)-set is in C, and the
progression hypergraph of a subset is the induced subhypergraph. So **C is closed under deleting vertices**,
and A for C implies A for (4,5)-sets. (Same class as I11 in github.com/hturcotte1/Erdos-757; see
`../LITERATURE.md` / PR #259.)

Known: A holds in C for maximum degree 2 (Henning–Yeo, EJC 24(2) 2017, P2.50), and for `n ≤ 24` and
`n = 26, 27` given the outside computer proof of B (I11) for `n ≤ 27`; the only open cell up to 27 points
is `(n, m, τ) = (25, 23, 11)`. A follows from Henning–Yeo Theorem 6 when `19m + 9h ≤ 15n` (`h` = isolated edges; `19m ≤ 15n` when `h = 0`), and from B when `7m ≤ 6n`.
So the hard regime is **nearly saturated** hypergraphs, `m` close to `n − 2`.

Observation (motivation for section 4): Chvátal–McDiarmid (1992) prove `6τ ≤ 2n + m` for **every** 3-uniform
hypergraph. A is the same inequality with `m/6` improved to `m/9`, and must use the three rules of C
(each one is needed: `F₇` itself violates A, and so do non-sparse linear graphs).

## 2. Smallest counterexample: deletion lemmas (proved; Lean-checked in `Lab/Erdos757/MinCounterexample.lean`, PR #281)

Let `H ∈ C` violate A with `n` as small as possible, so `9τ(H) ≥ 3n + m + 1`, and every proper induced
subhypergraph satisfies A.

**Lemma 0 (deletion).** If `S ⊆ Y ⊆ V`, `Y ≠ ∅`, and `S` meets every edge that meets `Y`, then
`9|S| ≥ 3|Y| + e(Y) + 1`.
*Proof.* `H − Y ∈ C` is smaller, so `9τ(H − Y) ≤ 3(n − |Y|) + (m − e(Y))`. A transversal of `H − Y` plus `S`
is a transversal of `H`. Combine with `9τ(H) ≥ 3n + m + 1`. ∎

**Lemma 0' (removal drops τ a lot).** For every nonempty `W ⊆ V`,
`τ(H) − τ(H − W) ≥ ⌈(3|W| + e(W) + 1)/9⌉`. In particular, if `e(W) ≥ 6|W| − 9` then
`τ(H − W) = τ(H) − |W|`, i.e. **`W` lies inside some minimum transversal**.
*Proof.* Same comparison, without choosing `S`. ∎

Consequences (each a direct instance):
1. `H` is connected (A is additive over components, so one component would already violate it), and has no isolated vertex (`S = ∅`).
2. **Every vertex lies in a minimum transversal** (`W = {v}`), and `d(v) ≤ 5` (`S = Y = {v}`).
3. **Two vertices with `e({u, v}) ≥ 3` lie together in a minimum transversal** (`|W| = 2`). Three vertices
   meeting at least 9 edges lie together in one; four meeting at least 15 edges, and so on.
4. Let `L(v)` be the set of other vertices all of whose edges contain `v`. Then `3|L(v)| + d(v) ≤ 5`
   (`S = {v}`, `Y = {v} ∪ L(v)`). So a vertex of degree ≥ 3 has `L(v) = ∅`, and a vertex of degree ≤ 2 has
   `|L(v)| ≤ 1`.
5. **Leaves.** If `d(u) = 1` with edge `{u, a, b}`, then `d(a) = d(b) = 2`. (By 4, `d(a), d(b) ≤ 2`; if
   `d(a) = 1` then `u, a ∈ L(b)`.) Every minimum transversal through `u` avoids `a` and `b`, and by 3 for every
   vertex `x` with `e({u, x}) ≥ 3` there is a minimum transversal containing `u` and `x` but not `a, b`.
6. **Pairs.** For any two vertices `u, v`, with `Z` the set of other vertices all of whose edges meet
   `{u, v}`: `3|Z| + e({u, v} ∪ Z) ≤ 11`. For two vertices of degree 5 (or degree 5 and 4 when not adjacent),
   `Z = ∅`.

These are exactly the constraints the outside window-cell searches use (they get `d ≤ 4` at
`(25, 23, 11)` because they use B at 24 points, which is stronger than A there).

## 3. What pure deletion cannot do

Deletion lemmas never reduce 2-regular hypergraphs (duals of cubic graphs), which satisfy A with room to
spare (a cubic graph on `N` vertices has a matching of size about `4N/9`, and A needs only `3.5N/9`). The same
was found for the 9/17 bound (`ledger/henning-yeo-plan.md`). So a proof needs either edge additions
(allowed in C as long as the result stays linear, `F₇`-free and sparse — but in a saturated `H` sparsity
blocks every addition after a deletion, see section 5) or a global argument for the irreducible part.

## 4. Route under study: Chvátal–McDiarmid with shrinking (idea)

Their induction allows edges of sizes 1, 2, 3 and **shrinks** edges when a vertex is declared outside the
transversal. The mixed-size target would be `9τ ≤ 3n + m₃ + 3m₂ + c₁m₁`; for graphs alone (`m₃ = 0`) it reads
`τ ≤ (n + m₂)/3`, which is true (Caro–Wei: `1/(d+1) ≥ (2 − d/2)/3` for all `d ≥ 0`), tight on a triangle and a
single edge. Open: which hereditary version of linear / `F₇`-free / sparse survives shrinking.

## 5. Saturated case (notes)

If `m = n − 2` then `H − Y` is again saturated-or-less, and adding any edge to `H − Y` breaks sparsity when
`H − Y` is still saturated. So in the saturated case every reduction must delete at least as much weight as it
adds. Tight examples (the ten 14-point blocks) have minimum degree 2 and maximum degree ≤ 4.

## 6. Status after day 1 of the burst (2026-11-30)

- **A holds for every (4,5)-set with at most 30 points** (census seat, our own engine plus our Lean
  Henning–Yeo; PRs 312 and 351 merged up to 28 points, PR 835 merged for 29–30). `f(25) = 15`.
- **Q8**, an 8-point, 6-edge member of C (edges (0,3,5) (0,4,6) (1,4,5) (1,6,7) (2,3,6) (2,5,7)), is never
  realisable (certificate `../census/Q8.md`). Every abstract violator of A in C up to 30 points contains Q8.
- At every A-tight cell of C with n ≤ 23, the realisable classes are exactly the Q8-free ones (`../tight/TIGHT.md`,
  PR 1363, in review). There is no short universal list of forbidden patterns (119 edge-minimal ones on 8–12 points).
- **Working target A′:** `9τ ≤ 3n + m` for every Q8-free member of C. It implies A, holds for n ≤ 30, and is
  sharp exactly at the real tight structures up to 23 points. A proof can therefore stay purely combinatorial:
  linear, F₇-free, sparse, Q8-free.
- Separate record: `c ≥ 9001/17000` (reweighted Henning–Yeo on linear, F₇-free hypergraphs with no 3-regular
  sub-hypergraph; seat 2 notes in `seat2-perturbed-hy.md`; Lean-checked, `nine001_le_sSup` in `Lab/Erdos757/LowerBoundK.lean`, PR 300).
- **Structure of a smallest counterexample to A′** (`../aprime/README.md`): no cut vertex; a leaf forces an exactly
  tight Q8-free structure with a leaf; the stronger target T (`9τ ≤ 3n + m − [leaf]`) reduces to leafless,
  cut-vertex-free hypergraphs plus "tight with a leaf". In class C, tight-with-a-leaf is exactly where Q8 appears.
