# Erdős #757: random-greedy route to a lower bound (notes, 2026-11-29)

Exploration notes from a fourth proof route, separate from the minimal-counterexample (proof lead), perturbed
Henning–Yeo (`../seat2-perturbed-hy.md`) and tree/domination (`../trees/`) routes. **Nothing here is a new bound.**
The section 1 lemma has a paper proof (it's elementary). Sections 2–4 are computer experiments (Monte Carlo, not exact).
Section 4 is a **negative** result: it shows why the obvious way to make this route rigorous fails.

Notation as in `../README.md`: class C = linear, F7-free, `e[S] ≤ |S| − 2`. `n` vertices, `m` edges, `τ`
transversal number, `α = n − τ`, `d(v)` degree.

## 1. Free reduction to maximum degree 3 (proved, paper)

For `0 ≤ c ≤ 3/4` let **B_c** be the inequality `3τ ≤ (3 − 4c) n + c m`.

**Lemma.** Let K be any class of 3-uniform hypergraphs closed under deleting a vertex (with its edges). If every
member of K with maximum degree ≤ 3 satisfies B_c, then every member of K does.

*Proof.* Induction on `n`. If `v` has degree `d ≥ 4`, then `τ(H) ≤ τ(H − v) + 1` and by induction
`3τ(H) ≤ (3 − 4c)(n − 1) + c(m − d) + 3 = (3 − 4c)n + cm + c(4 − d) ≤ (3 − 4c)n + cm`. ∎

Consequences.
- `c = 6/11` gives exactly Conjecture B (`11τ ≤ 3n + 2m`). So **B for (4,5)-sets follows from B for members of C
  with maximum degree ≤ 3.** (A smallest counterexample to B already has `d ≤ 3` by the deletion lemma; this is the
  same fact, stated for the whole family B_c.)
- With `m ≤ n − 2`, B_c gives `α ≥ cn`. So **any `c` for which the Δ ≤ 3 members of C satisfy
  `α ≥ c(4n − m)/3` is a lower bound for the #757 constant.** Per vertex, the target is `Σ_v c(12 − d(v))/9`.
- B-tight Δ ≤ 3 members of C (engine of `../../cell25`, run with `D = 3`, slack 0): `(3,1,1)`, `(10,7,4)`
  (4 classes), `(14,12,6)` (2 classes), `(17,13,7)` (6 classes); **none** at `n = 19, …, 25`: the slack-0 cells `(19,10,7)`, `(20,14,8)`, `(21,18,9)`, `(22,11,8)`,
  `(23,15,9)`, `(24,19,10)`, `(25,12,9)` are empty with `D = 3` (given B for smaller sizes, as the engine assumes), and
  `(25,23,11)` has no `d = 3` member (`../../cell25/README.md`, branch `d = 3`). `(26,16,10)` was still running. Script: `tight3.py`.

## 2. Random greedy is close to optimal on every hard small case (experiment)

Algorithm G: visit the vertices in a uniformly random order and keep a vertex unless it completes an edge with two
already-kept vertices. Implied constant of a hypergraph: `c(H) = 9·E|G| / (12n − 3m)` (section 1 target).

- All 5,763 Δ ≤ 3 members of C in the engine cells (near-tight for B, `n ≤ 17`, at most 300 per cell):
  **min c(H) ≈ 0.5374** (cell `(12,10,5)`). Every 14-point B-tight block: `E|G| ≈ 7.95` vs `α = 8`. (`greedy_c.py`)
- 300 random gluings of the worst 12 small cases (connecting edge, kept in C): min ≈ 0.5406 (`glue.py`).
- Random hill-climbed Δ ≤ 3 members of C, `n = 20, 30`: ≥ 0.542 (`bigsearch.py`).
- Hypertree limits: `P(v ∈ G) = 0.6667, 0.6143, 0.5675` for `d = 1, 2, 3` (ODE `q' = (1 − q²)^{d−1}`). These meet (d = 1) or exceed
  the B targets `2/3, 20/33, 6/11`, so on large-girth parts random greedy even satisfies B.
- Degree-dependent priorities (degree-3 vertices later) help a little: min 0.5425 on a 250-graph sample (`prio.py`).

So **empirically, random greedy gives `c ≈ 0.537` on every case we have**, against the proved 9001/17000 ≈ 0.5295.

## 3. Locality (experiment)

`I_1 ⊆ G ⊆ I_2`, `I_3 ⊆ G ⊆ I_4`, … where `I_0 = V` and `v ∈ I_k` iff no edge `{v,a,b}` has `a, b` earlier and in
`I_{k−1}`. `P(v ∈ I_3)` depends only on the radius-3 ball. On the tight blocks, `I_3` already gives 0.536–0.543 and
`I_5` equals greedy (`trunc.py`). A radius-2 two-round variant (Caro–Tuza set, then Caro–Tuza on the residual
hypergraph) gives only ≈ 0.503 (`a2.py`), so radius 3 is needed.

## 4. Negative: local accounting loses too much

A rigorous version needs a **local** inequality: per vertex, `P(v ∈ G) − c(12 − d(v))/9 + (charge received) ≥ 0`, with
charge rules that depend on local types. Per vertex alone it fails badly (some degree-3 vertices have
`9P/(12 − d) ≈ 0.465`, next to leaves with `P ≈ 0.8`). The LP below finds the best `c` for which some
type-based charge rule works on all sampled vertices (Monte Carlo probabilities, +0.01 slack in our favour):

| vertex types | charge moves between | best c |
| --- | --- | --- |
| degree only | co-edge vertices (`edgelp.py`, edge-role weights) | 0.512 |
| degree only | distance ≤ 3 (`flowlp2.py`) | 0.509 |
| radius-1 profile | co-edge vertices (`flowlp.py`) | 0.516 |
| radius-1 profile | distance ≤ 2 (`flowlp2.py`) | 0.522 |
| radius-2 profile (2,255 types) | co-edge vertices (`flowlp3.py`) | 0.527 |

All are **below 9001/17000**, even with rules fitted to the sample (the radius-2 rule doesn't generalise:
held-out vertices hit thousands of unseen type pairs). The deficits sit inside whole small blocks and are only
repaid by averaging over the block. So a local-discharging proof of the greedy bound would need block-level
types (radius ≥ 3 and charge moving ≥ 3 steps), and probably can't be done with a finite enumeration of moderate
size. **Verdict: random greedy is a good heuristic picture, not a practical proof route at this radius.** What's
worth keeping: the section 1 reduction, and the fact that B-tight Δ ≤ 3 structures seem to stop at 17 points.

## Files

`greedy_mc.py` (Monte Carlo greedy), `greedy_c.py`, `glue.py`, `trunc.py`, `a2.py`, `pervertex.py`,
`edgelp.py`, `flowlp.py`, `flowlp2.py`, `flowlp3.py` (charge LPs; they cache Monte Carlo data in `pv.pkl`),
`bsearch.py` (class checks), `bigsearch.py`, `prio.py`, `tight3.py` (B-tight Δ ≤ 3 cells via `../../cell25/engine.py`).
Cells are read from `out/cells/` (run `tight3.py` first; needs `libnauty-dev` and `../../cell25/ext` built).
