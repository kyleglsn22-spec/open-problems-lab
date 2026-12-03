# Proposals for Erdős #757 / A′ — lens: counting, weighting, matching theory

Three proposals, best first, then one finding against an existing lab conjecture and a "killed" list.
Everything marked "ran" was run in this pass with the scripts in this folder
(`tour/b/`).
The container has no `networkx`, `pysat` or `ortools`, so I could not run the repo scripts. `lib.py` re-implements
`val(I)` (own Edmonds blossom) and τ (own branch and bound), and takes `linear`, `pebble_circuit`, `has_f7_q8`
verbatim from `conjb_caseA_anneal.py`. Self-checks: the 11-point LOC example of `casea_loc.py --selftest`
reproduces (I = {3,5} has val 0, no (1,1) move, a (2,2) move exists), and τ = 8 on an extremal 20-point circuit.
All hand arguments below are unaudited.

Notation (as `CASEA.md` §3): Z a near-cubic circuit on n = 9k + 2 points, m = 9k + 1; I a set of pairwise
non-adjacent degree-3 points ("hubs"), h = |I|; R the edges avoiding I; G the intersection graph of R;
δ(I) = |R| − 2ν(G); val(I) = h − δ(I); τ(Z) ≤ 4k iff some I has val ≥ k + 1.

---

## Proposal 1

**Title.** SLICE: work on the slice |I| = k + 1 (few hubs, perfect pairing), not on maximal I.

**Wall.** 3 (case (A)).

**Statement.** Let Z be a case-(A) circuit (linear, near-cubic, circuit of the count matroid, F₇- and Q8-free,
n = 9k + 2, k ≥ 2).
- *SLICE-0 (existence).* There is a set I of exactly k + 1 pairwise non-adjacent degree-3 points with δ(I) = 0,
  that is, the 6k − 2 edges avoiding I can be perfectly paired into 2-stars. (m − 3(k + 1) = 6k − 2 is always even,
  so there is no parity obstruction.) SLICE-0 gives val = k + 1, hence τ(Z) ≤ 4k, hence (A) is empty.
- *SLICE-1 (local form).* On the slice of independent (k + 1)-sets, every I with δ(I) > 0 has a single swap
  (remove one hub, add one degree-3 point non-adjacent to the rest) that lowers δ. SLICE-1 implies SLICE-0.
- *Lemma CROWD (hand proof, see below; holds for every I, maximal or not).* For every S ⊆ R and the components K of
  G − S, with P_K the points of K, d_K the doors in P_K, ex(K) = |P_K| − 2 − |K| ≥ 0, and η_K the number of
  incidences (p ∈ P_K, hub edge through p):
  δ(I) ≤ max over S of (1/3) Σ over odd K of (η_K + d_K − 3 − 3 ex(K)).
  Consequences: δ(I) ≤ h + (1 − |S|)/2 for the Tutte set S; an obstruction at h = k + 1 has |S| ≤ 2k − 3, at most
  |S| odd components with η_K ≤ 3 − d_K, and therefore at least δ ≥ 2 "crowded" odd components (η_K ≥ 4 − d_K, and
  η_K ≥ 4 − d_K + 3 ex(K) in general, so crowded components are tight or nearly tight sets fenced in by hub edges).

*Proof of CROWD.* Components of G − S are point-disjoint. An R-edge through a point of P_K is in K or in S. So the
edges at P_K outside K number σ_K + η_K = 3|P_K| − d_K − 3|K| = 6 + 3 ex(K) − d_K, where σ_K counts incidences with
S-edges; ex(K) ≥ 0 because P_K is a proper set of a circuit. Each S-edge has 3 points, each in at most one P_K, so
Σσ_K ≤ 3|S|. Then odd(G − S) − |S| ≤ Σ_{K odd} (1 − σ_K/3), and 3 − σ_K = η_K + d_K − 3 − 3 ex(K). Tutte–Berge.
The bounds follow from Ση_K ≤ 6h and Σd_K ≤ 3. ∎

**What it would close.** SLICE-0 closes the tight family (A) at all sizes, including the base cell (28,25,12) that
the cell25 engine cannot reach (`CASEA.md` §2). It does not touch walls 1–2. What remains after CROWD is the
exchange step: given an I on the slice with δ ≥ 2 and its Gallai–Edmonds picture, move one hub off a crowded
component to a free point without creating a new crowded component. The new freedom compared with §3.4–3.6 is that
on the slice only k + 1 of the 9k − 1 degree-3 points are hubs, so at most 7(k + 1) points are blocked and (for
k ≥ 5) there is always a free point non-adjacent to every hub; with maximal I a swap target must be a "private"
neighbour and is almost rigid.

**Why it might be true / work.**
- G is K_{1,4}-free for every I (the neighbours of an R-edge through one of its three points form a clique). By
  Sumner's theorem (r-connected, K_{1,r+1}-free, even order ⇒ perfect matching) δ(I) = 0 whenever G is
  3-connected. With maximal I the graph G is subcubic and falls apart (that is where loners, the set A and the
  window come from). With k + 1 hubs, G keeps 6k − 2 of the 9k + 1 vertices of a 6-regular-like line graph.
- The lab's whole window analysis (COUNT, GCOUNT, R1, swap criterion) is forced by maximality: h ≥ (6k + 2)/4.
  The target only needs h = k + 1. The lexicographic tie-break of LOC pushes |I| up; SLICE pushes it down.
  `CASEA.md` §3.2 already saw the symptom ("a single point with a perfectly matchable remainder is a local optimum
  on every circuit tested") and read it as a nuisance.
- CROWD says an obstruction needs hub edges to fence in at least two odd, (nearly) tight pieces. With hub density
  1/9 that is a rare local event, and it is exactly what the data shows (below: 89% of bad sets are one isolated
  R-edge with all six neighbouring edges hub edges).
- F₇-freeness is visibly used: SLICE-1 fails on the F₇-planted 20-point circuit (2 stuck sets) and on no F₇/Q8-free
  circuit tested. The lab's own a_x = 6 trap (a hub with all three edges on two loners is the F₇ template) is the
  same local picture as a hub fencing two crowded single-edge components.

**Cheapest test.** (a) Exhaustive SLICE-1 on all 224 extremal 20-point circuits
(`results/casea/circ20_extremal.txt`; `pmhub2.py FILE 20` here, about 2 s per circuit; I covered 120 of the 224).
(b) Adversarial: adapt `casea_loc_anneal.py` so the objective is "fraction of independent (k + 1)-sets with δ > 0"
and, separately, "number of slice sets with no improving swap", at 20, 29 and 38 points. A single F₇/Q8-free
circuit with a stuck slice set kills SLICE-1; a circuit with no perfect (k + 1)-set kills SLICE-0 (and would be a
circuit whose optimum needs δ > 0, worth knowing in itself). (c) Check Lemma CROWD numerically by asserting
δ(I) ≤ h + 1/2 on every sampled I (cheap, in `casea_window.py` style).

**Prior-art check.** Closest: `CASEA.md` §3.2 (LOC, tie-break remark), §3.4–3.6 (all for maximal I),
`case-a-new-ideas.md` Proposal 1 (first moment over random-greedy *maximal* I: margin collapses adversarially,
mean/n ≈ 0.10 < 1/9), and `loc-swap-route.md` (swap criterion for maximal I; Duh–Fürer comparison, which the lab
shows reduces to the same window). SLICE is a variant of LOC in that it is again a local-search statement on the
star account. It differs in the search space (fixed small |I|, δ = 0 target, perfect matching instead of
deficiency bookkeeping) and in the counting lemma: CROWD is GCOUNT without maximality (GCOUNT's "t ≥ 1 at every
non-hub" term is replaced by the Ση ≤ 6h budget). I did not find the slice |I| = k + 1 or Sumner's theorem
anywhere in `CASEA.md`, `STARS.md`, `NEGATIVE.md` or the hardcore notes.

**Evidence gathered (ran).**
- `pmhub.py`, exhaustive over all independent (k + 1)-sets:

| circuits | with a perfect (k+1)-set | fraction of (k+1)-sets with δ = 0 (min / mean over circuits) |
|---|---|---|
| 224 extremal, n = 20 (τ = 8 = 4k) | 224 | 0.866 / 0.959 |
| 150 random, n = 20 | 150 | 0.901 / 0.978 |
| 300 random, n = 11 | 300 | 0.444 / 0.883 |
| F₇-planted, n = 20 | 1 | 0.695 |

- Same, 3,000 random (k + 1)-sets per circuit: 20 random n = 29: min 0.912, mean 0.981; 10 random n = 38: min 0.971;
  the designed "saturated" circuits of the Finding below, n = 38 (3 circuits) and n = 56 (2): min 0.982 and 0.981.
  The fraction does not visibly decay with k up to 6.
- `pmhub2.py` (exhaustive, 120 of the 224 extremal 20-point circuits): 941 bad slice sets, every one has δ = 2
  exactly, **0 without an improving single swap**. Shapes of G: 841 "isolated R-edge + one 9-vertex component",
  84 connected, 11 (3,7), 4 (1,1,8), 1 (5,5).
- `pmhub3.py` (sampled bad slice sets): n = 29: 495 bad, 0 stuck; n = 38: 269 bad, 0 stuck; saturated n = 38: 104
  bad, 0 stuck; saturated n = 56: 95 bad, 0 stuck. All δ = 2.
- F₇-planted 20-point circuit (`circ20_f7_planted.txt`): 51 bad slice sets, **2 stuck**. So the hypothesis is used.
- `curve.py`, larger slices h = k + 1 + 2j (needs δ ≤ 2j): P(val ≥ k + 1) is 0.98 to 1.00 for every h tried at
  n = 38 and 56 (for example n = 56: h = 7: 0.983, h = 9: 1.000, h = 11: 1.000), and mean val grows with h. So a
  first-moment route has linear room at density slightly above 1/9, which the maximal-I version lacked.

**Risk.** SLICE-0 surviving the adversarial test: about 65%. What kills it: a circuit whose optimal I all have
δ > 0 (then the statement must be "h = k + 1 + 2j with δ ≤ 2j", which CROWD still handles but less cleanly).
SLICE-1 surviving: about 45%; the 20-point evidence is exhaustive only on 120 circuits and the larger sizes have
no extremal test circuits (same caveat as LOC). Even if both survive, the proof still needs the exchange step,
and the per-site obstruction rate is not small enough for a bare union bound (bad sets are about 2%, not
o(1/k)), so a proof needs either the exchange argument or a local-lemma style argument on crowded pieces.

---

## Proposal 2

**Title.** NW ("no waste"): T\* for maximum degree 3 as a perfect-pairing statement, and what 14 means in it.

**Wall.** global (maximum degree ≤ 3 part; bears on wall 3 directly and on the atom case only where Δ ≤ 3).

**Statement.** Let H be a connected member of Q with maximum degree ≤ 3, def = 3n − 3m. By the star account
(`STARS.md` §2), s(H) = def − m/2 + (9/2)·max_I val(I), and val(I) ≡ m (mod 2).
- *NW.* If s(H) ≤ 2, the maximum of val is attained by some I with δ(I) ≤ 1 (δ = 0 if m is even, 1 if m is odd):
  some minimum transversal has at most one point whose star is a single edge.
- *T\*-PM (the form to prove).* If H is not a block, there is an I with δ(I) ≤ 1 and
  9·val(I) ≥ m + 2 − 2·def. This is T\* for Δ ≤ 3 plus the claim that the witness can be taken waste-free.
- Reading of "14": for a tight member (def = 6, m = n − 2), s = 0 iff max val = (m − 12)/9. Blocks with Δ ≤ 3 are
  exactly "m = 12, val = 0": the 12 edges pair perfectly and **no** two non-adjacent hubs leave a perfectly
  pairable remainder. T\* above 14 points says that from m = 13 on some hub set beats pure pairing by the amount
  the count requires. So the global statement is a Tutte-type one: "every independent hub set of the target size
  has a Tutte obstruction" must be shown impossible beyond 14 points, and Lemma CROWD of Proposal 1 (which only
  uses sparsity; in general out(K) = 6 + 3 ex(K) − def_K) says each obstruction consists of crowded (nearly) tight
  pieces.

**What it would close.** Nothing by itself. It converts job (a) for Δ ≤ 3 into the same shape as SLICE: in a
smallest counterexample every hub set of the target size (about (m − 2·def)/9, a small fraction of the points) has
at least two crowded tight pieces around it. That is a statement the deletion lemmas cannot see (they never use a
matching), and it is where sparsity and F₇ enter through tight sets, the same exit as HT5″. Remaining: extend to
degree 4 (7 of the 9 blocks, S_0–S_2 and the 21-point atom have a degree-4 point; a 4-star is worth 7), and the
exchange step.

**Why it might be true / work.** Same mechanism as Proposal 1: few hubs, K_{1,4}-free remainder, so matching
deficiency is exceptional rather than typical. On data the optimum is always waste-free up to parity.

**Cheapest test.** Run `slice_all.py` logic inside `star_account.py`'s enumeration (25,346 max-degree-3 classes up
to 12 points, all slacks) for T\*-PM, and on the (21,19,9) cell for NW. A class with s ≤ 2 whose optimal partitions
all have two or more 1-stars kills NW; a non-block class with no waste-free witness kills T\*-PM. Under an hour.

**Prior-art check.** `STARS.md` §5 "Lone edges" records that at (10,1) and (17,1) the 10 classes whose optimal
partitions need a 1-star use no 3-star; that is the parity case δ = 1 of NW and agrees with it. `star_account.py`
verified the identity, and CO-OPT (`STARS.md` §3) says every maximal I is optimal at s ≤ 2. NW is the opposite end:
the *smallest* optimal I, with δ ≤ 1. Not in `NEGATIVE.md`. It is a regularity statement like CO-OPT, and
`STARS.md` warns such statements give no bound on τ by themselves; the difference here is that T\*-PM is an
upper-bound statement (it exhibits the transversal).

**Evidence gathered (ran).** `slice_all.py` on the near-tight catalogue, Q8-free classes with Δ ≤ 3 (2,172
classes; 6,320 with a degree-4 point skipped): the least δ among optimal I is 0 on all 2,141 classes with m even
((10,8,4): 61, (12,10,5): 149, (14,12,6): 2 blocks, (17,14,7): 1,702, (19,16,8): 227) and 1 on all 31 classes with
m odd ((8,5,3): 2, (10,7,4): 4, (15,11,6): 19, (17,13,7): 6). No exception.

**Risk.** NW surviving the 12-point all-slack test restricted to s ≤ 2: about 80% (it already passed the near-tight
file, which is the same population up to 19 points). T\*-PM on all slacks: about 60%; high-slack tree-like classes
may need several 1-stars for the optimum, but T\*-PM only asks for the T\* threshold, not the optimum. Usefulness is
the real risk: about 30% that it leads to a proof step, since it shares the missing exchange step with Proposal 1
and does not yet cover degree 4.

---

## Proposal 3

**Title.** First moment on sparse random hubs with an explicit obstruction budget (alteration, not maximal greedy).

**Wall.** 3.

**Statement.** Reduction. Let I be a random independent set of h = k + 1 + 2j degree-3 points (j = ⌈εk⌉). (A) is
empty if E[δ(I)] < 2j + 2, since val ≡ k + 1 (mod 2) and val ≥ k + 1 iff δ ≤ 2j. By CROWD, δ(I) is at most 1 plus
the largest number of pairwise point-disjoint crowded odd pieces, where a piece is a connected set K of R-edges
with η_K ≥ 4 − d_K + 3 ex(K). Target lemma: for a suitable local rule for I (for example each degree-3 point
draws a uniform label and becomes a hub if it beats all neighbours and its label is below a threshold giving
density 1/9 + 2ε), the expected number of crowded pieces of size at most L is below (2ε − 1/L)·k for some fixed
ε, L, in every case-(A) circuit.

**What it would close.** (A) for all k above a fixed bound, leaving finitely many sizes; the base cell would still
need Proposal 1 or a computation. Remaining difficulty: large crowded pieces (a big odd component fenced by many
hub edges). CROWD handles them by count only (each needs η_K ≥ 4 − d_K, and there are at most n/L of size > L),
which is why the ε-room is needed.

**Why it might be true / work.** The idea seat's first-moment test (`case-a-new-ideas.md`) failed for lack of
linear room: maximal greedy has mean val/n ≈ 0.10 adversarially against the needed 1/9. On sparse slices the
measured loss is tiny: P(δ > 2j) ≤ 0.02 at every h tried, so E[val]/n ≈ h/n − 0.001, and h/n can be set anywhere
between 1/9 and about 0.2. The expectation of a count of bounded-size crowded pieces under a local rule is a
finite sum over local configurations, which is the "checkable inequality" form.

**Cheapest test.** Adversary for the measured quantity: anneal circuits at n = 29, 38 to minimise mean val of
random independent h-sets at h = k + 3 and h = k + 5 (reuse `advmean2.py` from `idea-seat-casea/` with the
sampler changed from maximal greedy to "first h compatible points"). Kill: a F₇/Q8-free circuit family with mean
val ≤ k − 1 at every h. Also count crowded pieces of size ≤ 5 directly on the 224 extremal circuits and compare
with δ, to see how lossy the CROWD budget is.

**Prior-art check.** A variant of the idea seat's Proposal 1 (first moment + parity), honestly so. The changes are
the distribution (sparse, tunable density instead of maximal) and the bound on δ (CROWD pieces instead of
Biedl-type deficiency bounds for subcubic graphs, which need maximality).

**Evidence gathered (ran).** `curve.py`: 224 extremal n = 20: h = 3: mean val 2.92, P(val ≥ 3) = 0.961 (worst
circuit 0.847); h = 5: mean 2.88, P = 0.938. 10 random n = 38: h = 5, 7, 9: mean 4.97, 6.49, 6.98; P = 0.983, 0.999,
0.996. Saturated n = 56: h = 7, 9, 11, 13: mean 6.97, 8.84, 10.01, 10.47; P ≥ 0.983. The threshold k − 1 is 1, 3, 5.
No adversarial run was made. I did not compute the CROWD budget itself, only δ.

**Risk.** About 50% that the measured margin survives an adversary. About 20% that the CROWD budget is tight
enough to prove the target lemma without extra structure: the true bad rate is about 2% per circuit, but the
number of *potential* crowded single edges under a density-1/4 hub-edge model is not small (an edge with at least
4 of its 6 neighbouring edge slots on hub edges), so the budget may overshoot 2εk and a sharper local analysis
(which crowded pieces are really unmatched) would be needed.

---

## Finding against an existing conjecture: LOC(1,1) is false from 38 points on

Not a proposal; it changes what wall 3 should aim at. `CASEA.md` §3.3 reports "LOC(1,1) bad: 0" at 20, 29 and 38
points and §3.6 reads the data as "dropping one hub is the move that matters". Counting shows where that breaks:
the profile at the top of the window, h = 2.5k, s = 1.5k + 1, R = loners only, 2k − 1 points with all three edges
hub edges, hub types (ΛΛ, ΛΛ, OO) and (ΛΛ, ΛO, OO) (Λ = loner points, O = the other points). Every hub has an edge
meeting no loner, so R1 fails; no non-hub degree-3 point has a single hub neighbour, so there is no swap.

- `stuck38.py` builds such circuits at random (about 1 success in 220 tries; checks with the repo's `linear`,
  `pebble_circuit`, `has_f7_q8`). Three at n = 38 (`sat38.txt`) and two at n = 56 (`sat56.txt`).
- In each, I = {0, …, h − 1} is maximal, val(I) = k − 1 (3 at n = 38, 5 at n = 56), and **no (1,1) move improves
  (val, |I|)** (`lib.improving`, full (1,1) neighbourhood). A (2,0) move (remove two hubs whose OO edges share a
  point) does improve in each, so LOC(2,2) is not refuted.
- First circuit (n = 38, hubs 0–9, loners {10,11,12}, …, {28,29,30}, doors 10, 19, 28; points 31–37 have all three edges on hubs):
  (10,11,12) (13,14,15) (16,17,18) (19,20,21) (22,23,24) (25,26,27) (28,29,30) (0,31,34) (0,18,25) (0,11,17)
  (1,34,36) (1,21,23) (1,14,17) (2,32,37) (2,19,30) (2,12,23) (3,35,36) (3,16,28) (3,18,27) (4,33,37) (4,13,30)
  (4,12,26) (5,33,35) (5,20,22) (5,25,29) (6,31,32) (6,10,29) (6,16,24) (7,33,34) (7,15,26) (7,14,20) (8,32,35)
  (8,11,27) (8,15,22) (9,36,37) (9,21,24) (9,13,31)
- These circuits are far from extremal: τ = 14, 14, 13 at n = 38 (4k = 16) and τ = 20 at n = 56 (4k = 24). So
  the saturated profile is a bad local optimum on easy circuits, not a route to a counterexample of (A).
- Not verified with the repo's `casea_loc.py` (no `networkx` here); the lab should rerun it on `sat38.txt`.
- An adversary inside the saturated family that tries to remove all (2,0) moves (`anneal22.py`, k = 4) did not
  get below 13 improving pairs in short runs and its longer runs hit the time limit with no result. Whether
  LOC(2,2) survives designed profiles is open; hand counting shows hubs confined to one loner pair block (2,0)
  moves, but at most 1.5s of the 2.5k hubs can be confined, so a blocked design is not ruled in or out.

## Killed during this pass

- "A (1,1)-move proof of LOC (R1 or one swap) suffices for the window": killed by the saturated circuits above.
- "A single linear inequality τ ≤ An + Bm other than T\* through the block point": no such line exists, since
  the blocks (m/n = 6/7, τ/n = 3/7) and the S_K family (τ = 4K at n = 9K + 2, m = 9K) both lie on the T\* line; a
  degree-refined version needs extra statistics and I did not find one worth proposing (no LP solver here; not run).
- "Choose hubs pairwise at distance ≥ 3 so that crowded pieces cannot form": greedy gives only about n/31 such
  hubs, below the k + 1 ≈ n/9 needed.
- "G is 3-connected for a random (k + 1)-set, so Sumner applies directly": at hub-edge density 1/4 a positive
  fraction of R-edges have degree ≤ 2 in G, so 3-connectivity fails for random I; Sumner is only a sufficient
  condition for designed I.

Time spent (your estimate, minutes): 130
Files read: BRIEF.md; aprime/README.md, NEGATIVE.md, CASEA.md, STARS.md, ATOM3.md §9–13, ATOM3C.md §6 and §10,
casea_loc.py, conjb_caseA_anneal.py, aprime_core.py (head), make_classes_pkl.py; notes
erdos757-hardcore/case-a-new-ideas.md and loc-swap-route.md (first 150 lines); the near-tight class catalogue and
results/casea circuit files (as data).
