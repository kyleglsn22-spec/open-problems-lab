# Erdős #757: why the 8/15 reweighting is stuck (negative result, Dec 4 2026)

**Status:** negative result and data. This is not a proof, and the target is not shown to be false.
The 8/15 attempt is parked (again on Dec 5, after a second review round, §6). The proved record stays at 17/32 (claim 757-74, PR 4597).

**Credit.** The weights (P, A, B, C, S) = (15, 4, 3, 0, 2), i.e. `15 τ ≤ 4n + 3m` with strict slack 2, were proposed
by an external AI review of this repository (Gemini). The analysis below is ours.

**Target.** 15 τ ≤ 4n + 3m on class K (linear, 3-uniform, F7-free, no nonempty 3-regular sub-hypergraph), with
strict slack 2 for graphs that have a leaf and no exceptional vertex. If it held, every (4,5)-set would have a Sidon
subset of at least 8/15 of its size.

## 1. The three failing steps are one step

The reweighted proof (`reweight.py 15 4 3`, see `../reweight/README.md` in PR 4597) fails in exactly three `omega`
steps. All three are in Claim 4, and they are the same reduction:

| Step | What is deleted |
| --- | --- |
| Claim44 `H3_K` (H₃ not in K) | x, v₁, v₂ and a vertex s of S₀ (H-degree 3) |
| Claim46 `claim46` (main case) | x, v₁, v₂ and the centre r of the F7 copy R (H₃-degree 3) |
| Claim46 `claim4_end` | x, v₁, v₂ and a vertex of S₀ (H₃-degree 3) |

Each deletion costs two transversal vertices and drops the weight by 4·4 + 3·5 = 31. Strictness needs 2·15 + 2 = 32.
A vertex of degree 4 or more gives 34, so every failure has the deleted vertex of degree exactly 3.

In a minimal counterexample, a failure forces two things. The reduced graph H′ is exactly tight
(4n + 3m = 15 τ), and τ(H) = τ(H′) + 2. A tight component of H′ that has a leaf is an isolated edge: the strict part
of the induction rules out the others, and a pendant H₁₀ adds slack 1.

## 2. Sanity data: the target looks true

- **Class C.** C means linear, F7-free and e(U) ≤ |U| − 2, which is where real (4,5)-sets live. We ran
  `../../../cell25/engine.py` (with the I11 guard). Up to 22 points, the only connected classes with slack at most 1
  are the single edge (slack 0) and the H₁₀ gadgets (slack 1). The cells (13,8,5), (16,9,6), (19,10,7) and
  (22,11,8) are empty.
- **I11 implies the target.** I11 is 11τ ≤ 3n + 2m, checked outside for n ≤ 26 and not audited here. For a
  connected graph with 3m ≥ n it implies 15τ ≤ 4n + 3m.
- **Failing configurations are far from tight.** Annealing around the Claim 4.6 configuration (R, the leaf edges and
  up to 6 extra points) never got below slack 5. Adding one or two edges to H₁₀ never gave slack at most 1 with a
  leaf. So the shortfall of 1 is in the argument, not in the hypergraphs.

## 3. Route 1: a stronger induction statement (false in K)

The statement: every connected graph with at least 2 edges has 15τ + 1 ≤ 4n + 3m. Isolated edges stay tight.

- **Why it would work.** It closes all three steps. In each one, the reduced graph has a vertex of degree ≥ 2, so
  some component has 1 unit to spare:
  - `H3_K`: the Q-edges at another vertex of S₀ survive.
  - `claim46`: R is not closed, so some vertex of R keeps two edges.
  - `claim4_end`: two centre lines of R meet at r.
- **What else it costs.** We ran a scratch Lean experiment, a copy of the proof with "+1" in every type-1
  reduction (not committed). Besides the three steps, only four steps need the extra unit:
  - the `LocalDelW` table;
  - Claim 6 (deleting a degree-3 vertex next to a degree-2 vertex);
  - `Star3`;
  - `Star5`.
- **It is false in class K.** The counterexample is X9 (`x9_check.py`):

      (0,1,2) (1,3,4) (1,5,6) (3,5,2) (4,6,7) (8,0,7) (8,3,6) (8,4,5)

  - It has 9 points, 8 edges and τ = 4. It is linear, F7-free and has no 3-regular sub-hypergraph.
  - Its weight is 4·9 + 3·8 = 60 = 15·4, so it is exactly tight.
  - It is the 8-point leaf graph (slack 2) plus one vertex of degree 3. That is exactly where Claim 6 is tight.
  - X9 is not in class C (8 > 9 − 2).
- **Moving the induction to class C does not help.** Claim 4 adds the edge S₀, and that can break e(U) ≤ |U| − 2
  by 2. Only class K is closed under that step.

## 4. Route 2: computer-checked local tables (not converging)

This works like the Claim 4.6 `Hr` tables. We take local pictures of Claim 4.6 with deg r = 3: the copy R, the
leaf edges, which labels carry outside edges, and then branches on new outside edges. A case is closed by one of
two witnesses:
- a plain deletion in H, with drop ≥ 15|X| + 2;
- a deletion in H₃ plus one vertex.

| Search | Pictures | Open |
| --- | --- | --- |
| `local_depth0.py`, depth 0 | 2,835 | 318 |
| `local_branch.py`, depth 3 | | 2,853 |
| `local_branch.py`, depth 4 | | 3,125 |
| `local_branch.py`, depth 5 | | 11,253 |

The open cases grow with depth.
- Larger deletions (up to 7 points) close none of a 40-case sample.
- Counting a created leaf as worth 2 closes 86 of a 200-case sample. That is not rigorous, because the component
  could be exceptional.
- A typical stuck picture is an H₁₀ gadget with outside edges at several inner points.

## 5. What might still work (untested)

- A new Claim 4 argument that uses the strict induction hypothesis on leaves created by the deletion, with a full
  treatment of exceptional (pendant H₁₀) components. The 43% figure above suggests this is the right lever. It is
  several days of work.
- A potential with extra terms, for example for degree-2 vertices. A plain −D·n₂ term fails on the 8-point leaf
  graph (n₂ = 5, slack 2), so it would need a full linear-programming redesign of the proof's constraints.
- A class between C and K that excludes X9-like tight graphs and is still closed under the Claim 4 edge addition.

## 6. Second review round (Dec 5 2026)

A second external AI review (Gemini) proposed two lemmas and a plan ("Path A"). We checked it.

**What holds up**
- **Lemma 1.** A leaf that is not on an isolated edge gives slack at least 1. The strict induction applies to the
  leaf's component; a closed H₁₀ gives 61 = 60 + 1, and a pendant gadget gives 46 = 45 + 1.
- **Lemma 2.** In a tight leafless graph, every pair of vertices lies in some minimum transversal. Deleting the pair
  drops the weight by at least 17 > 15.
- **Effect on the tables.** With Lemma 1, `local_depth0.py` drops from 318 open cases to 30, as claimed.
- **A second tight graph.** X9₂ = 012, 034, 056, 135, 146, 278, 367, 458.
- **Claim 1B.** The class-C graph E12 = 134, 156, 352, 467, 807, 836, 845, 9AB, A01, B02 (A = 10, B = 11) has
  H₃ = X9, taking v₁, v₂ = 10, 11 and S₀ = 012. So no class between C and K that is closed under the Claim 4 edge
  addition can exclude X9.
- **Path A data.** X9₁ and X9₂ are the only connected tight leafless K-graphs up to 15 points. This is exhaustive:
  `nauty-genbg -cq -d2:3 -D3:3 -Z1 n m | ./tight_tau n m T | python3 tight_filter.py n` for the possible cells
  (n, m, T) = (9, 8, 4), (12, 9, 5), (15, 10, 6). The first run without the degree cap (`-D20:3`) gives the same result.

**New facts (ours, valid inside the induction)**
- **Max degree 3.** A tight graph has no vertex of degree 4 or more. Deleting a vertex of degree d drops the weight by
  4 + 3d, while τ drops by at most 1.
- **Shape of a tight graph.** It has n ≡ 0 (mod 3) and m < n. A tight leafless K-graph has a degree-2 vertex, because
  all degrees 3 would make it 3-regular.
- **Forced sets.** Let drop(S) = 4|S| + 3e(S) + 4·iso(S), where e(S) counts the edges that meet S and iso(S) counts
  the vertices left isolated.
  - If drop(S) > 15(|S| − 1), then S lies in some minimum transversal.
  - drop(S) > 15|S| is impossible.
  - If drop(S) = 15|S|, then G − S is tight again.
- **No exact pair in X9₂.** X9₂ has no pair with drop exactly 30, only exact triples. So "delete two vertices and
  recurse" can't be the whole classification proof.

**Why Path A is parked**
- **Claim 4.6 tables.** We added the tight-graph facts to the branch tables (`local_branch_tight.py`). The open cases
  at depth 3, 4 and 5 are now 1,514, 1,390 and 9,118. The tables still diverge.
- **Classification search.** A local search for the classification around a degree-2 vertex (`tight_local.py`) also
  diverges: 1,997, 18,567 and 668,719 open cases at depth 3, 4 and 5.
- **Where it sticks.** The stuck pictures are long runs of degree-2 vertices, which no local deletion can see.
  - The pure degree-2 case falls to the cubic-graph matching bound ν ≥ (4m − 1)/9.
  - Mixed cases need a global argument, in effect an equality-case analysis of the whole proof. We estimate 1 to 2
    weeks with Lean, with an uncertain outcome.

## Files

| File | What it does |
| --- | --- |
| `x9_check.py` | Library-free check of X9: linearity, F7-freeness, no 3-regular sub-hypergraph, brute-force τ |
| `hg.py` | Small helpers: τ by branch and bound, the F7 test, linearity, a sufficient K test (empty 3-core) |
| `local_depth0.py` | The depth-0 local check of Claim 4.6 at (15, 4, 3, 0, 2) |
| `local_branch.py` | The branching local search; the argument is the depth |
| `tight_tau.c` | Reads bipartite graph6 from `nauty-genbg` (points, then edges) and keeps the graphs with τ ≥ T |
| `tight_filter.py` | Keeps the F7-free graphs without a 3-regular sub-hypergraph (exact test) |
| `local_branch_tight.py` | `local_branch.py` with leaf gain (Lemma 1) and the tight-graph facts (`LG`, `TC` environment flags) |
| `tight_local.py` | Local search for the classification of tight leafless graphs around a degree-2 vertex |
