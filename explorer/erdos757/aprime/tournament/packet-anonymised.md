# Anonymised proposal packet

Proposals come from three independent seats (scratch folders s1, s2, s3 under tour/critic/). Order is shuffled.



## X1 (scripts in s3)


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



## X2 (scripts in s1)


### Title
WA′: the fractional (weighted) form of A′, i.e. the Dvořák–Sereni–Volec strengthening of the Heckman–Thomas analogy

### Wall
global

### Statement
**Conjecture WA′.** For every H ∈ Q there is a transversal distribution with P(v ∈ T) ≤ b_H(v) = 1/3 + d(v)/27 for
every point v. Equivalent forms (LP duality; the second is the one to test, the third is the one to prove with):
- (weights) for every c: V → R≥0 there is a transversal T with c(T) ≤ Σ_v c(v)(9 + d(v))/27;
- (fractional colouring) there are measurable sets ψ(v) ⊆ [0,1] with μ(ψ(v)) ≥ (18 − d(v))/27 and
  ψ(a) ∩ ψ(b) ∩ ψ(c) = ∅ for every edge abc (ψ(v) = the times at which v is in the independent set V − T).

c ≡ 1 gives 9τ ≤ 3n + m, so **WA′ implies A′** (not T\*; it says nothing about strictness). Because the set of
marginal vectors is up-closed, the marginals may be taken exactly equal to b_H. In a slack-0 member this forces a
distribution on **minimum** transversals with marginals exactly (9 + d)/27.

Small hand lemmas for a counterexample (H, c) to WA′ with the fewest points (all short, unaudited):
- **W0.** c > 0 everywhere, H is connected, and c(N(v)) < (18 − d(v))·c(v) for every v (delete v, pay c(v)); with
  c ≡ 1 this is the known d ≤ 5.
- **W-CUTV (no cut vertex, no hypothesis needed).** If H = H1 ∪ H2 meet only in v, take valid distributions D1, D2 and
  couple them so that {v ∈ T1} and {v ∈ T2} are nested. T1 ∪ T2 has P(v) = max(p1, p2) ≤ 1/3 + max(d1, d2)/27 ≤ b_H(v),
  and all other marginals are unchanged.
- **W-BRIDGE (no 1-edge cut except a pendant leaf edge).** Let e = {a, b, c} with a on side V1, b, c on side V2 after
  deleting e, and |V1| ≥ 2. Apply WA′ to H1 = H[V1] and to H2⁺ = H[V2] + {b, c, z} (z new; in Q as in Lemma 9; it has
  |V2| + 1 < n points). In H2⁺ the event B = "T misses b and c" lies inside {z ∈ T}, so P(B) ≤ 10/27, and b, c already
  carry their full H-degree. Couple so that P(B − {a ∈ T1}) = max(0, P(B) − P(a ∈ T1)) and add a on that event. The
  marginal of a becomes max(P(a ∈ T1), P(B)) ≤ max(1/3 + (d(a) − 1)/27, 10/27) ≤ b_H(a). The one-point-per-side case
  is the same. This is exactly DSV's Lemma 3.3 ("permute the colours on one side").
- **W-EC (weighted edge criticality).** For every edge e, every valid distribution of H − e misses e with probability
  > 1/9 (otherwise patch e with its cheapest point, using the 1/27 each point of e gains).

### What it would close
- If proved: A′ outright, hence 5/9. It would do so by a different induction, with hypothesis WA′ instead of T\*, so
  the three walls (which are slack-0/−1/−2 residues of the T\* induction) would not have to be closed in their present
  form.
- What would remain: essentially the whole case analysis, redone in weighted form. I checked by hand that the leaf
  case is **not** free in this setting: for the gadget u, a, b (edges uab, acd, bef) one needs a valid distribution of
  L = H − {u, a, b} in which {c, d} and {e, f} are each met with probability ≥ 16/27 and both missed with probability
  ≤ 5/27; two pendant edges give only ≤ 10/27 for the last number, and the Lemma 5 edge g = cde gives "never both
  missed" but no control of P(miss {c, d}). So 2-edge cuts and leaves need "correlation" lemmas (the analogue of DSV's
  Proposition 3.1), which I do not have.
- It does not explain why 14 is special and, on the data, it does not see Q8 (see Evidence). So it is a new frame,
  not the missing idea.

### Why it might be true / work
- Precedent, checked in the paper (arXiv 1301.5296, pages 7–9): Dvořák–Sereni–Volec prove the fractional form of
  Heckman–Thomas by a minimal-counterexample induction on exactly this kind of statement, demand f(v) = (8 − deg v)/14
  per vertex, with "nails" (demand (7 − deg)/14) around two "dangerous" graphs (C5 and a subdivided K4). The README
  already notes the Heckman–Thomas analogy for T\*; the fractional strengthening has not been tried here.
- In our problem the plain degree weights need no correction term on any class tested: the nine blocks are exactly
  tight, not exceptional. That is cleaner than DSV's setting.
- What the weighted hypothesis buys: (i) reductions may be **mixed** with probabilities, so one never needs a single
  reduction with gain ≥ 0; (ii) pieces are glued by **coupling** distributions, and the only interface data are the
  joint laws of a few boundary events, instead of the integer cost profiles of `ATOM3.md` §1; (iii) cut vertices and
  bridges cost five lines and no F3.
- A richer invariant comes with it: the set Λ(H) of vectors λ ≥ 0 with b_H − λ still feasible ("slack polytope").
  A′ says Λ ≠ ∅, s(H)/9 is its largest coordinate sum. On data the slack is usually, but not always, movable to any
  single point (see Killed, FS), so Λ carries information that the number s does not.

### Cheapest test
`wa.py` here: column generation with numpy NNLS and an exact weighted-transversal search; an infeasible case returns
a weight vector c violating the inequality. Next checks, each under an hour:
1. All 118,969 connected Q8-free classes on ≤ 12 points (`gen.py 12` builds the list without networkx; 11 points took
   46 s and reproduces 6,946 and the census counts 9, 12, 70, 517, 6,516; then `wa_small.py`).
2. The slack-1 cell (21,19,9) of `atom3_ht5_21.py` (25,589 classes; about 25 ms per class).
3. An adversary: anneal members of Q on 20–29 points to minimise the LP margin (largest t with t·b_H feasible).
   A single H ∈ Q with a violating c kills the proposal.

### Prior-art check
- `NEGATIVE.md` §5 (MIX, M3, M3′): weights on a mixed graph / transversals avoiding X. Those are integral statements
  with a different right-hand side, and they fail through leaves. WA′ with c = 1 + λ·1_X gives only
  s ≥ j(18 − d)/3 for a point in every minimum transversal (weaker than M3′'s 12 − 2d) and nothing for leaves; the 30
  seventeen-point classes that kill MIX/M3 are in the near-tight file and satisfy WA′.
- `proof/trees/README.md` §4 ("the fractional relaxation is far too weak"): that is τ\*, a lower bound for τ. WA′ is a
  statement about the integral transversal polytope and is an upper bound for τ. Different object.
- `case-a-new-ideas.md`, idea 1 (first moment over random greedy I): one fixed random process and only its mean. WA′
  asks for the best distribution, with per-point marginals, and is decided exactly by an LP.
- `STARS.md` (CO-OPT, star account) and Fact P are regularity statements about minimum transversals; Fact M below is
  of that family but new.
- I grepped the repo `.md` files and the hardcore notes for "fractional", "weighted", "marginal", "polytope", "14/5",
  "Dvo": only the items above.

### Evidence gathered
All data, this pass, zero failures of WA′ in every line:
- **Fact M (exact).** Each of the nine blocks has a distribution on its minimum transversals (137–150 of them) with
  P(v ∈ T) = (9 + d(v))/27 exactly; `factM_exact.py` solves the weights in rationals (supports of 12–14 transversals,
  denominators 162–2,997). The uniform distribution on minimum transversals does not work (off by up to 0.23).
- All 9,401 classes of `near_tight_classes.log.gz` (8,492 Q8-free, up to 19 points; 909 with Q8, up to 23 points).
- All 7,124 connected members of C on ≤ 11 points, every slack (6,946 Q8-free + 178 with Q8).
- Case (A) circuits: the 224 extremal 20-point ones, 150 random at 20, 20 at 29, 10 at 38 points.
- The 21-point slack-1 atom of `NEGATIVE.md` §1.
- Honest caveat from the same runs: WA′ also holds for the tight Q8 classes at 14, 21, 23 points, for the F₇-planted
  20-point circuit, and for all 240 HT5 extensions H = M + gadget at 10/12/19 points (219 of them not sparse). So WA′
  follows A′ and is blind to Q8 and to the tight-set obstruction of HT5″.

### Risk
- Surviving the three further tests: about 85%. What kills it: a member of Q whose transversal polyhedron has a
  non-rank facet separating b_H; the likeliest place is a large member with a long 2-regular part.
- Leading to a proof: low, perhaps 15%. It is a stronger statement than A′, each reduction must work for every
  weight, and the correlation lemmas for leaves and 2-edge cuts are missing. Its value is that it is a clean,
  sharp, well-supported target with a proved template (DSV), and that it is cheap to keep testing.

---



## X3 (scripts in s2)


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



## X4 (scripts in s2)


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



## X5 (scripts in s2)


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



## X6 (scripts in s1)


### Title
TRANSFER: for linear 3-graphs, hereditary A′ already implies WA′ (so WA′ is free below, and at, a slack-0 counterexample)

### Wall
global (it feeds walls 1 and 2 with new necessary conditions)

### Statement
**Conjecture TRANSFER.** Let H be a linear 3-uniform hypergraph (no sparsity, F₇ or Q8 assumption) such that
9τ(F) ≤ 3n(F) + m(F) for every sub-hypergraph F (every set of edges of H). Then H satisfies WA′.

Polyhedral reading: the point b_H is cut off from conv(transversals) + R₊ⁿ only by rank inequalities
x(V(F)) ≥ τ(F) of sub-hypergraphs. (The converse direction is trivial only in the form "WA′ for H and all its
sub-hypergraphs implies hereditary A′"; WA′ for H alone is weaker, because it uses host degrees.)

**Consequence used below (Fact M\*).** A smallest T\* counterexample H with s(H) = 0 satisfies A′ hereditarily, so
under TRANSFER it has a distribution on minimum transversals with P(v ∈ T) = (9 + d(v))/27 exactly. Then:
- any two points u, v with d(u) + d(v) ≤ 8 are both avoided by some minimum transversal (b(u) + b(v) < 1);
- every gadget analysis becomes a table of exact frequencies. Two that I worked out by hand:
  - *HT5 (hub degree 1, `ATOM3.md` §10).* With S = T ∩ V(M): P(y ∈ T) = 13/27 (then S is a minimum transversal of M
    and one k is used); P(y ∉ T, S good and minimum with exactly one x, two k's) = 6/27; P(y ∉ T, S good of size
    τ(M) + 1 holding ≥ 2 x's, one k) = 8/27; nothing else has positive probability, and the marginals of S on M
    are (9 + d_H(v))/27 point by point.
  - *Shape (α) (`ATOM3C.md` §10).* E|S| = t + 1 exactly on M′; the five possible types of minimum transversal of H
    (y with e = 1, a = 1; y with e = 2, a = 0; no y with a = 3; no y with e = 1, a = 2; no y with e = 1, a = 1 and
    two k's) have probabilities p, q, q, 9/27 − q, 6/27 with p + q = 12/27 and one free parameter q ∈ [0, 9/27].

### What it would close
Nothing by itself. It would make WA′ (Proposal 1) available, at no cost, for every web below the smallest
counterexample of the **existing** T\* induction and for that counterexample when its slack is 0. That turns each
open residue into a finite linear system on the piece M or M′ (frequencies above plus exact point marginals), which
is a new necessary condition next to (a), (b), (c) of §10 and next to the HT5 conditions. What remains: showing these
systems are infeasible for large sparse M. On the data they are feasible (all 240 HT5 extensions satisfy WA′), so the
systems do not replace the tight-set argument; they add to it.

### Why it might be true / work
- Data: no linear 3-graph on ≤ 11 points separates the two statements, including 22,933 classes outside C.
- For 0/1 weights the statement is A′ for an induced sub-hypergraph, with room to spare (host degrees ≥ induced
  degrees, and every edge leaving S adds 1/27 per incidence). For a two-level weight c = 1 + λ·1_S it asks for one
  transversal that is good for H and for H[S] at once, and the boundary incidences of S supply extra budget exactly
  where the two requirements conflict. The first proof target is this two-level case; the general case is a chain
  S1 ⊂ S2 ⊂ … and should go by the same exchange step.
- If it is false, the counterexample is a concrete non-rank facet, which would itself be useful: it would say which
  extra inequality a weighted induction must carry (the analogue of DSV's nails).

### Cheapest test
- `hered.py N` here: lists every connected linear 3-graph on ≤ N points that satisfies A′ hereditarily (built edge by
  edge; a class is kept when it has slack ≥ 0 and all its one-edge-deleted components were kept) and runs `wa.py` on
  each. N = 11 took 8 minutes. N = 12 is the next step (the list grows about 5×; under an hour on 4 cores if split
  by edge count).
- Sharper and cheaper: the two-level form only. For each class and each S, compare min over transversals of
  |T| + λ|T ∩ S| with Σ_V b + λΣ_S b for λ ∈ {1, 2}; this is a bitmask loop and can run on the 12-point class list
  and the near-tight file in minutes.
- Kill: one hereditary-A′ linear 3-graph failing WA′.

### Prior-art check
Nothing in `NEGATIVE.md` or the notes is of this type. Nearest: `STARS.md` CO-OPT ("every set of non-adjacent
degree-≥3 points lies in a minimum transversal at slack ≤ 2") and Fact P, which are also statements that minimum
transversals are spread out; `ATOM3.md` §13.2 ("deleting points cannot prove HT5″"), which TRANSFER respects: the
frequencies it yields are true in the non-sparse examples too. It is not a weight scheme in the sense of MIX.

### Evidence gathered
Data, this pass:
- `hered.py 11`: 30,057 connected linear 3-graphs on ≤ 11 points satisfy A′ hereditarily (7,124 are the members of
  C; the other 22,933 violate sparsity). All 30,057 satisfy WA′.
- The 909 Q8-containing near-tight classes (14–23 points, slack 0–2) satisfy WA′; so do the 219 non-sparse HT5
  extensions (16 and 23 points, slack 0). These are outside Q and are the natural places for TRANSFER to fail.
- Fact M (Proposal 1) is the case "H a block".
- Hand: the two frequency tables above (unaudited; the HT5 one is forced by E[#k] ≤ 33/27, P(y) ≤ 13/27 and
  E|S| ≤ τ(M) + 8/27, with equality throughout).

### Risk
- Surviving 12 points and the two-level test: about 70%. It is a statement about all linear 3-graphs, so it has more
  room to fail than WA′ on Q. If it fails only outside C, restrict it to C and nothing above changes.
- Usefulness even if true: moderate. The frequency systems are feasible on every data configuration, so they will
  not kill HT5 or (α) alone.

---



## X7 (scripts in s3)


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



## X8 (scripts in s3)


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



## X9 (scripts in s2)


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



# Appendix: other sections from the seats' files


## [s2] Killed during this pass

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


## [s3] Finding against an existing conjecture: LOC(1,1) is false from 38 points on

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



## [s3] Killed during this pass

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


## [s1] Killed during this pass

- **RB (rainbow colouring).** "Every H ∈ Q has a 3-colouring of its points with Σ_e (3 − #colours on e) ≤ m/3" (it
  would give A′ by averaging the three colour classes; blocks need exactly 4 and reach it). Fails on 3 of the 316
  Q8-free near-tight classes on ≤ 14 points, e.g. (10,8,4): 067 123 189 279 359 469 478 568 needs 3 > 8/3 (`rb_test.py`).
- **WA″ (any split of an edge's 1/9).** "b stays feasible when each edge gives its whole 1/9 to one chosen point",
  equivalently τ_c ≤ Σ c(v)/3 + Σ_e min_e c/9. This is the form that would reduce to A′ on H[S] for 0/1 weights.
  Fails on 9 of the same 316 classes, e.g. (12,10,5): 012 047 19a 28a 34b 356 59b 68b 789 7ab with c = 0 on point 0,
  1 on points 1–7, 2 on points 8–b: τ_c = 6 > 53/9 (`wa2.py`). Only the even split (WA′) survives.
- **FS (floating slack).** "In a connected non-block H ∈ Q the marginal of any one point can be lowered by 1/9."
  Fails on 4 of 297 near-tight classes on ≤ 12 points; in the slack-1 class 0·8·9 0·a·b 1·3·b 1·6·7 2·3·a 2·4·5 4·8·a
  5·9·a 6·8·b 7·9·b the points 8 and 9 take only 2.5/27 (`fs.py`). So a per-point form of T\* is false as stated.
- **"WA′ detects the HT5 tight set."** No: all 240 HT5 extensions satisfy WA′ (`ht5_wa.py`).
- **Leaf case from marginals alone (hand).** In the WA′ induction the leaf gadget is not reducible using only
  marginals, pendant edges and the Lemma 5 edge (numbers in Proposal 1).



## [s1] Scripts in this folder
`lib.py` (near-tight reader, Q8/F₇ tests, τ, colouring search), `marg.py` (NNLS), `wa.py` (WA′ test, near-tight),
`gen.py` (class enumeration without networkx), `wa_small.py`, `wa_circ.py`, `hered.py`, `factM_exact.py`,
`ht5_wa.py`, `wa2.py`, `fs.py`, `rb_test.py`, `blockD.py`; logs `wa_all.log`, `marg14_0.log`.
Note: two runs (`wa.py 23 15`, 3.7 min, and `hered.py 11`, 9.6 min) exceeded the tool's 2-minute foreground limit and
were moved to the background by the harness; both finished and their results are the ones quoted.
Caveats on my own code: feasibility is decided numerically (residual < 1e-9), with exact rational confirmation only
for the nine blocks; class de-duplication uses a refinement hash, validated only by matching the census counts.

Time spent (your estimate, minutes): 200
Files read: BRIEF.md; aprime/README.md, NEGATIVE.md, STRUCTURE.md, CASEA.md, STARS.md, ATOM3.md §1–4 and §8–13, ATOM3C.md §6–10, aprime_core.py, forced_vertices.py (head), atom3_ht5_sparse.py; slack/blocks.py; notes erdos757-hardcore: case-a-new-ideas.md, residue-222.md, loc-swap-route.md, residue-i-gadget.md, loc-proof-step1/2.md; arXiv 1301.5296 pp. 1–9. Not read: GAD.md, DOORS.md, JOBA.md, EDGE3.md, CONJB.md, CASEB.md, ATOM3B.md.
