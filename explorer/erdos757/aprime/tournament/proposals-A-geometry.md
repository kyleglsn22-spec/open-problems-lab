# Proposals for Erdős #757 (A′ / T*), lens: finite geometry and structure

All scratch scripts and logs named below are in
`tour/a/`.
Everything marked "ran" was run in this pass with my own bitmask code (the repo's `aprime_core.py` needs `pysat`,
which is not installed here, so I re-implemented linearity, sparsity, F₇, Q8 and τ; my HT5 counts reproduce the
repo's 21 / 187 / 32 configurations at 10 / 12 / 19 points). Nothing below is a proof.

Notation used throughout: r(H) is the rank of the edge set in the count matroid (the largest sparse sub-family of
edges, "sparse" = e[S] ≤ |S| − 2), and def(H) = m − r(H). Members of C have def = 0.

---

## Proposal 1

**Title.** A′ with rank: 9τ ≤ 3n + 2m − r(H) on the class closed under adding edges

**Wall.** Global (closes wall 3 if true; removes the sparsity exit from walls 1 and 2 and from Conjecture B).

**Statement.** Conjecture A′_ext. Every linear 3-uniform hypergraph H with no F₇ configuration and no Q8 satisfies

    9 τ(H) ≤ 3n + m + def(H) = 3n + 2m − r(H).

So an edge that is dependent in the count matroid weighs 2 instead of 1. No sparsity is assumed. On Q this is A′.
Both sides add over components and over one-point gluings (r adds there).

**What it would close.**
- *Case (A) outright.* A circuit Z on 9k + 2 points has m = n − 1 and def = 1, so 9τ ≤ 4n = 36k + 8 and τ ≤ 4k.
- *Every sparsity blocker with one dependent edge.* If L ∈ Q has an unmeetable triple X and L + X is linear and
  F₇/Q8-free, then 9(τ(L) + 1) ≤ 3n + m(L) + 1 + [X dependent], so s(L) ≥ 7 when the blocker is sparsity. That is
  Conjecture B for the sparsity blocker ((A) and (B) of `CONJB.md` Theorem I together), with the known equality
  value 7. In Lemma T3 the exit "f lies in a tight set" is then only possible when E_x = 3.
- *What remains.* F₇/Q8 blockers (`DOORS.md`) are untouched. The lab's lemmas use "only blocks are tight" (T*), and
  the extended class has new equality cases (see evidence), so a T*-style list of equality cases for A′_ext would be
  needed before Lemma 9-type arguments carry over with the same constants. With plain A′_ext, Lemma 9 gives
  s_ext ≥ 5 instead of 6.

**Why it might be true / work.**
- The class "linear, F₇-free, Q8-free" is closed under deleting points, deleting edges, **and adding any edge that
  keeps linearity and creates no F₇/Q8**. `ATOM3.md` §13.2 and `JOBA.md` say a proof needs surgeries that add edges,
  and that sparsity is where they get blocked. Here a sparsity failure is not an exit; it costs one unit.
- The one-dependent-edge case is equivalent, given A′, to the sparsity case of Conjecture B, which the lab already
  believes. The new content is def ≥ 2 and the single uniform statement.
- For average degree ≥ 4.72 (7m ≥ 11n) it follows from Henning–Yeo's 17τ ≤ 5n + 3m for F₇-free linear 3-graphs,
  using r ≤ n. So it is only new in the low-degree range, where the tight objects live.
- Deleting a point of degree d lowers the right side by between 3 + d and 3 + 2d, so "a forced point costs ≥ 3"
  survives, and the one-point gluing check passes for the same reason.

**Cheapest test.** Exhaustive, under 1 CPU-hour: take the class list behind `forced_vertices.py` (all 118,969
connected Q8-free classes up to 12 points, `classes_12.pkl`), and for each class L and each pair of addable triples
f1, f2 (linear, no F₇/Q8 created, at least one of them dependent) compute τ(L + f1) and τ(L + f1 + f2) and check
9τ ≤ 3n + m + def. A violation needs an unmeetable triple at s(L) ≤ 6 (already excluded by the F+ data) or two
triples that no minimum transversal meets together at s(L) + def ≤ 15. The second kind has never been searched.

**Prior-art check.** `NEGATIVE.md` §5 (MIX, M3) changes weights of *shrunk* edges; this changes the weight of
*dependent* edges and keeps 3-uniformity. `CASEA.md` 1.3 notes delete-and-add moves cannot contradict T* in a
near-cubic Z; that is a remark about deletion, not about this class. `CONJB.md`/`README.md` Conjecture B is the
def = 1 instance (honest: for def = 1 this is a restatement of an open conjecture, not a new result). I found no
statement in the repo or notes with r(H) or with a class closed under edge addition.

**Evidence gathered (ran).**
- Weight 1 for dependent edges is false: the 9-point circuit
  (0,6,7) (1,10,11) (2,8,9) (6,8,10) (6,9,11) (7,8,11) (7,9,10) (0,1,2) (Pasch, three pendant edges, closing triple)
  is linear, F₇-free, Q8-free, every proper subset sparse, near-cubic with three degree-2 points, τ = 4, so
  3n + m − 9τ = −1. With weight 2 it is an **equality case** (36 = 36). (`qplus.py`, checked again by brute force.)
- Annealing falsifier for 3n + 2m − r − 9τ on n ≤ 9, 10, 11, 12 points, m up to n + 3, about 170 s each
  (`aext.py`, logs `aext_*.log`): minimum found 0, never negative; the minima are (9, 8, 7, 4) circuits.
- All HT5 data: H = M + gadget at 16 points has slack 0 and def 1, fine. T3 instances at 12 and 19 points
  (`qplus.py`): 9 additions M′ + f that are linear, F₇/Q8-free and non-sparse have slack exactly −1, none below.
- Cubic completions (Proposal 3 data): 7,300 F₇/Q8-free completions of near-tight classes, def between 2 and 5,
  none violates even the stronger 9τ ≤ 4n.

**Risk.** About 55% that it survives the exhaustive two-edge test up to 12 points; about 30% that it is true in
general. Killer: a web with s + def ≤ 15 carrying two disjoint triples that no minimum transversal meets together,
with no F₇/Q8 after adding both. If it dies at def = 2 only, the def ≤ 1 form still gives case (A) and is still worth
stating as the common form of A′ and Conjecture B.

---

## Proposal 2

**Title.** HT5 has a 12-point kernel: replace the sparsity statement HT5″ by a deletion statement (PATCH)

**Wall.** 1.

**Statement.** Call (Y, I) a *cheap patch* of a web M if I ⊆ Y, I meets every edge that meets Y, and
9|I| ≤ 3|Y| + e(Y) (e(Y) = edges meeting Y).

- *Lemma PATCH (short, hand-checkable).* Let M ∈ Q have slack 1, T* below, and an HT5 configuration x1, x2, x3, p, q.
  If (Y, I) is a cheap patch with Y disjoint from the five points and Z = M − Y, then τ(M) = τ(Z) + |I|, s(Z) ≤ 1,
  every minimum transversal of Z extends by I to one of M, and so no minimum transversal of Z that meets {p, q} holds
  two x's. Proof: τ(M) ≤ τ(Z) + |I| gives s(Z) ≤ s(M) + 9|I| − 3|Y| − e(Y) ≤ 1; if the inequality on τ were strict,
  s(Z) ≤ −8.
  Consequence in the atom H = M + gadget: W = Z + gadget is a proper induced sub-web with τ(W) = τ(Z) + 2 and
  s(W) = s(Z) − 1 ≤ 0, so W is a block and |Z| = 10. (This is Lemma 0 on H, read from M's side.)
- *Conjecture PATCH-HT5.* Every HT5 web on at least 13 points has a cheap patch disjoint from its five points.
  Equivalently: patch-free HT5 webs (the *kernels*) have 10 or 12 points.

**What it would close.** PATCH-HT5 plus Lemma PATCH reduce the hub-degree-1 case to "H is a block plus a patch Y
with 3|Y| + e(Y) = 9|I| and |Y| ≥ 15", which is the blown-up-block situation of `ATOM3.md` §7 (Lemma BLOW) and is
what would remain. HT5″ is not needed. The point of the change: by §13.2, HT5″ cannot be proved by deletion because
it is a statement about sparsity of H; PATCH-HT5 is a statement about M alone, true in the non-sparse examples too,
so deletion and induction on |M| are allowed again.

**Why it might be true / work.**
- In all data the five points sit in a 12-point tight set Z. The new observation is what the *rest* is: M − Z is
  always a cheap patch with equality (7 points, 6 edges, |I| = 3 at 19 points; 9 points, 9 edges, |I| = 4 at 21
  points), and Z is itself an HT5 web for the same five points. So the 12-point tight set is the kernel, and the
  tight set is a by-product: kernels at 12 points are (12,10,5) classes, which are tight as whole webs.
- Flat calculus that makes "tight set" canonical (one line each; 13.1 has only the union half):
  tight sets sharing ≥ 2 points are closed under union **and intersection**; a tight set absorbs any edge having two
  points in it. So maximal tight sets form a linear space on V (two points lie in at most one), and an outside edge
  meets a maximal tight set in at most one point. For the 19-point shape this turns "get b into the tight set" into
  "get x1 into it" (b is absorbed through the edge x1x3b).
- A patch-free M is locally like a least counterexample (every Lemma 0 inequality is strict away from the five
  points), so the degree and cut lemmas of `README.md`/`JOBA.md` apply to it nearly verbatim.

**Cheapest test.** Add two lines to `atom3_ht5_21.py`: for each of the 1,088 configurations at 21 points, test
(i) HT5 holds in the 12-point tight set Z for the same points, (ii) some 4 points of M − Z meet all 9 edges that meet
M − Z. About 45 minutes on 4 cores (the script's own runtime). One failure of (ii) with no other cheap patch refutes
PATCH-HT5; a failure of (i) alone does not.

**Prior-art check.** `ATOM3.md` §11 addendum has the 2-edge-cut picture at 19 points and says at 21 points "the tight
set, not the cut, is the robust obstruction". `NEGATIVE.md` §6 has "slack-1 core plus slack-7 piece across a 2-edge
cut" at 17/19 points. Neither states the self-covering patch, the localisation of HT5 to Z, or the reduction to
Lemma 0; the patch is the common form of the 2-, 3- and 4-edge cuts seen at 21 points. `NEGATIVE.md` §2 (ATOM-GAP)
is not contradicted: patches are not small cuts.

**Evidence gathered (ran).**
- 19 points: all 32 configurations localise to Z and M − Z is a cheap patch (7, 6, 3) (`x19.py`, inline check). The
  32 configurations use only 4 isomorphism classes of kernel Z, each with a chain of tight subsets of sizes
  8, 9, 9, 10, 10, 11.
- 21 points: a sample of 116 configurations in 58 classes (classes 9,001–12,600 of `cell_21_19_9_D5.txt`): all 116
  localise, and all 116 complements are cheap patches (9, 9, 4) (`loc21b.py`, logs `loc21b_9000.log`,
  `loc21b_11700.log`). The other 972 configurations were not reached.
- Negative: merges of pairs (Lemma C8 style) inside M, M − x's, M − b, etc. give nothing new on the 32
  configurations; the only exclusive pairs at slack ≤ 2 are co-edged (`mine19.py`).

**Risk.** 85% that the 21-point test passes in full (116 of 1,088 done). The real risk is the proof: PATCH-HT5 is a
classification statement of the same kind as T*, restricted to webs with an HT5 configuration, and I have no
argument for it. What could kill it: an HT5 web at 23 or more points whose complement of the tight set is not
self-covering.

---

## Proposal 3

**Title.** Case (A) is a statement about (v₃) configurations: 9τ ≤ 4v, via a triple cover

**Wall.** 3.

**Statement.**
- *Conjecture CONF.* Every connected 3-regular linear 3-uniform hypergraph on v points with no F₇ configuration and
  no Q8 has 9τ ≤ 4v.
- *Reduction (hand-checkable).* For a case-(A) circuit Z with doors d1, d2, d3, take three disjoint copies and add
  the three edges {d_i, d_i′, d_i″}. The result Z³ is connected, 3-regular, linear, and F₇/Q8-free (a copy of F₇ or
  Q8 cannot use one connecting edge, since its three points lie in different copies; F₇ has one disjoint pair of
  edges and Q8 three, and each choice forces two points of a connecting edge into one copy). It has 27k + 6 points
  and τ(Z³) ≥ 3τ(Z). CONF gives 3τ(Z) ≤ 12k + 8/3, so τ(Z) ≤ 4k.

**What it would close.** Case (A) at every k, with no hypothesis on whether the doors are co-edged. CONF is a clean
extremal statement with no circuit, door or sparsity condition, and its hypotheses are exactly F₇ and Q8. Remaining:
CONF itself. It is a strengthening of Henning–Yeo's bound (which gives 8v/17 here) under the extra Q8 condition.

**Why it might be true / work.**
- It is A′ continued to m = n, where a (v₃) configuration is the natural object and independent sets are its
  complete arcs. Möbius–Kantor 8₃ (τ = 4 > 32/9) is excluded by Q8, and the Fano plane satisfies it (27 ≤ 28).
- It is sharp: the triple cover of the 9-point circuit of Proposal 1 is a connected 27₃ configuration, linear,
  F₇/Q8-free, with τ = 12 = 4v/9 (ran). So the constant cannot be improved and equality cases exist beyond 14 points,
  which is information T* does not have.
- Regularity removes leaves, cut-type and door bookkeeping; the Levi graph is a cubic bipartite graph of girth ≥ 6
  with three perfect matchings (König), each an orientation "one head per line". This is where a global argument
  (Gallai–Edmonds on all of H, or a matching-rotation argument) has room that the circuit setting does not give.
- Relation to Proposal 1: A′_ext gives 9τ ≤ 4v + 2 on cubic H, which is too weak for the triple cover, so the two
  are independent routes to (A).

**Cheapest test.** The census of (v₃) configurations is known and small (1, 1, 3, 10, 31, 229, 2,036, 21,399 for
v = 7..14). Generate them with nauty (`genbg -d3:3 -D3:3 -Z1 v v`, the lab already uses nauty 2.8.8), drop those
with F₇ or Q8, compute τ. v ≤ 14 is minutes. The first sizes where 4v/9 is an integer or just above one (9, 18, 27;
and v = 11, 13, 20 where τ would have to exceed ⌊4v/9⌋) are the informative ones. Also cheap: complete the 87
twelve-point HT5 kernels plus gadget (16 points, 15 edges) to 16₃ where possible and check τ ≤ 7.

**Prior-art check.** `CASEA.md` §3 (LOC, R1, COUNT, GCOUNT) works inside Z with hubs and loners; `case-a-new-ideas.md`
has first-moment and hyperforest ideas. None completes Z to a regular object or uses a cover. `CASEA.md` 1.2 splits a
point (goes the other way). The Knuth estimate there says circuits cannot be listed at 29 points; CONF is tested on
the full configuration census at small v instead, where the list is complete.

**Evidence gathered (ran).**
- All 224 extremal 20-point circuits (τ = 8): adding the door triple never raises τ, so τ(Z⁺) = 8 ≤ 80/9; in 127 of
  them Z⁺ is a linear, F₇/Q8-free 20₃ configuration (`conf.py`). A single extremal circuit whose doors miss every
  minimum transversal would have refuted CONF.
- Random completions of the Q8-free near-tight classes with maximum degree 3 to cubic, F₇/Q8-free hypergraphs
  (`conf2.py`, `conf3.py`): 128 at 10–14 points (all completions, up to 2,000 per class), 76 at 15, 6,230 at 17,
  884 at 19 (4 per class). **τ never rose**, and 9τ ≤ 4v in every case. This includes cubic 14₃ completions of
  blocks S6 and S9 (τ = 6) and 12₃ completions of slack-1 classes (τ = 5), where one extra transversal point would be
  a violation.
- The sharp 27₃ example above (τ = 12 by exact search).

**Risk.** 65% that it survives the census to v = 14; 40% to v = 18 (the first size after 9 where equality is
possible and structured examples like covers of 9-point pieces appear). Killer: a near-cubic F₇/Q8-free piece P with
three doors, 9τ(P) ≥ 4n(P) − 2 and no minimum transversal through some door; its triple cover then violates CONF.
Case (A) counterexamples are exactly such pieces, so CONF is at least as hard as (A); the gain is the cleaner class
and a complete small census.

---

## Proposal 4

**Title.** Ternary structure of the blocks: F₇ and Q8 are the tight fragments of AG(2,3), and 7 of 9 blocks cover it

**Wall.** Global (explanatory; no closure claimed).

**Statement.** Three facts and one conjecture to test.
- (T1) An F₃-colouring is x: V → F₃ with x_a + x_b + x_c = 0 on every edge, i.e. every edge is monochromatic or
  rainbow. Every H ∈ Q has a non-constant one (the solution space has dimension ≥ n − m ≥ 2), and
  τ(H) ≤ n₀ + τ(H₁) + τ(H₂), where n₀ is the size of colour class 0 and H₁, H₂ are the monochromatic edges in
  classes 1, 2.
- (T2) The forbidden configurations are exactly ternary: F₇ = AG(2,3) minus two points; Q8 = Möbius–Kantor
  (AG(2,3) minus a point) minus two disjoint lines; Möbius–Kantor minus two meeting lines contains F₇. Both are
  tight sets and both have F₃-rank one less than their edge count.
- (T3) Data on the nine blocks: the bound in (T1) is attained by all nine; the cokernel of the 12 × 14 incidence
  matrix has torsion Z/9 for MT ≅ S5, Z/3 for S1, S2, S3, S6, S8, S9, and none for S4, S7. So seven blocks have
  F₃-rank 11 and map onto point sets of AG(2,3) with every edge going to a line or a point. In six of them the
  dependency is a spanning 10-edge sub-web with two hubs of degree 3 and twelve points of degree 2, each on one
  "+" and one "−" edge (a stretched Q8: Q8 is the same picture with no free triples).
- *Conjecture TERN-TIGHT (to test).* If H ∈ Q is connected with slack ≤ 1 and has no leaf, then some minimum
  transversal is "a colour class plus one point per uncovered monochromatic edge" (equality in (T1)).

**What it would close.** Nothing by itself. If TERN-TIGHT holds, minimum transversals of near-tight leafless webs
have a normal form (a 3-partition with no edge split 2 + 1), and the atom statement becomes a statement about one
ternary code per web: the least number of monochromatic edges is m minus the maximum weight in the code generated
by the functionals x_a − x_b. That would be a genuinely new handle on "why 14" (the mod 9 arithmetic of slack is
then visible as 3 × 3), but it is far from a proof.

**Why it might be true / work.** Tightness needs many transversals that hit most edges exactly once; a rainbow edge
is hit exactly once by each colour class. The blocks show the mechanism is exact there. F₇/Q8-freeness is exactly
"no tight injective piece of AG(2,3)", which is the first statement I know that says what the two forbidden
configurations have in common.

**Cheapest test.** `tern_opt.py` already computes the bound for every catalogue class; run it on the leafless
slack-1 classes at 17, 19 and 21 points and on the 510 slack-1 atoms of `joba_k2.py` (minutes). Also compute the
F₃-rank on the same sets: is rank deficiency over F₃ more common among atoms than among non-atoms?

**Prior-art check.** `README.md` Lemma 13 notes Q8 + X + X′ is Möbius–Kantor and F₇ is AG(2,3) minus two points, as
an explanation of one lemma. No file uses F₃-colourings, F₃-rank or the cokernel. `STARS.md`'s star account is a
different normal form (hubs, pairs, singles) and needs Δ ≤ 3.

**Evidence gathered (ran).** (`ranks.py`, `tern.py`, `snf.py`, `dp.py`, `ternstat.py`, `tern_opt.py`.)
- (T3) as stated. Baseline F₃-deficiency among Q8-free non-block classes: 12% at (12,10,5), 15% at (19,16,8), 20% at
  (17,14,7); among random near-cubic 20-point circuits 40%, among the 224 extremal ones 51%. So the enrichment at the
  blocks (7 of 9) is real but it is not a law, and S4, S7 are exceptions.
- Equality in (T1): 9 of 9 blocks, 5 of 5 at (10,7,4), 199 of 219 at (12,10,5), 65 of 71 at (10,8,4), 30 of 30 at
  (15,11,6). The 20 failures at (12,10,5) were not split by leaf / leafless, so TERN-TIGHT is untested as stated.
- The 10-edge sub-web has τ = 5 and slack 7 with no forced point, so "block = stretched Q8 plus two forced triples"
  is false (see Killed).

**Risk.** 35% that TERN-TIGHT survives the 12-point leafless check; if it does, 20% at 21 points. Even if it dies,
(T2) and the cokernel invariant are cheap filters worth having. Honest status: an observation with a weak
conjecture attached, not a route.

---

## Killed during this pass

- "A′ holds one level above sparsity with the same weights" (9τ ≤ 3n + m when e[S] ≤ |S| − 1): false, 9-point
  near-cubic circuit with slack −1 (Proposal 1 evidence). So T3's sparsity exit cannot be absorbed for free.
- "9τ₃ ≤ 3n + m", with τ₃ the ternary bound of Proposal 4 (T1): false on 20 of the 219 classes at (12,10,5).
- "Members of Q are F₃-independent" (edge vectors of full rank over F₃): false, the 3 × 3 grid (rows and columns)
  is in Q; 12–20% of near-tight classes are deficient.
- "A block is a stretched Q8 plus two forced triples": the spanning 10-edge sub-web has slack 7 and no forced point.
- Mining Lemma C8 merges for the 19-point shape (pairs among x1, x2, b versus p, q, v, x3 in M and in M minus one or
  two of the named points): only co-edged exclusive pairs occur, so no merge delivers b (`mine19.py`).
- CONF for non-regular completions is not claimed: A′_ext, not CONF, is the right form off the cubic case.

Time spent (your estimate, minutes): 210
Files read: BRIEF.md; aprime/README.md, STRUCTURE.md, NEGATIVE.md, ATOM3.md §9–13, ATOM3C.md §6–10, CASEA.md,
CONJB.md (grep only), atom3_ht5_shape.py, atom3_ht5_21.py (header), slack/blocks.py;
notes/erdos757-hardcore/case-a-new-ideas.md, residue-222.md (first part); data: tight/results/near_tight_classes.log.gz,
aprime/results/casea/circ*.txt, /mnt/project-files/erdos757/ht5-21-cells/cell_21_19_9_D5.txt.
One web search (generic query on transversal bounds for linear 3-uniform hypergraphs) to place CONF against
Henning–Yeo's 17τ ≤ 5n + 3m.
