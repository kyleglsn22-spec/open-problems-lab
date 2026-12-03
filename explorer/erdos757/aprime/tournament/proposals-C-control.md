# Proposals for Erdős #757 (A′), seat C

Two proposals, both "global" and both tested before writing. Neither proves A′. Neither closes one of the three
walls by itself; what they change is the induction hypothesis. Three other ideas were tested and killed (last section).

Notation: b_H(v) = 1/3 + d(v)/27 = (9 + d(v))/27 for a point v of H, so Σ_v b_H(v) = (3n + m)/9.
"Transversal distribution" = a probability distribution on transversals of H. Everything marked "hand" below is
unaudited. Everything marked "data" was run by me in this pass with the scripts in this folder (pure Python + numpy;
the repo scripts need `pysat`/`networkx`, which this container does not have, so I wrote self-contained ones and
checked my class enumerator against the lab's census counts).

---

## Proposal 1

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

## Proposal 2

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

## Killed during this pass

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

## Scripts in this folder
`lib.py` (near-tight reader, Q8/F₇ tests, τ, colouring search), `marg.py` (NNLS), `wa.py` (WA′ test, near-tight),
`gen.py` (class enumeration without networkx), `wa_small.py`, `wa_circ.py`, `hered.py`, `factM_exact.py`,
`ht5_wa.py`, `wa2.py`, `fs.py`, `rb_test.py`, `blockD.py`; logs `wa_all.log`, `marg14_0.log`.
Note: two runs (`wa.py 23 15`, 3.7 min, and `hered.py 11`, 9.6 min) exceeded the tool's 2-minute foreground limit and
were moved to the background by the harness; both finished and their results are the ones quoted.
Caveats on my own code: feasibility is decided numerically (residual < 1e-9), with exact rational confirmation only
for the nine blocks; class de-duplication uses a refinement hash, validated only by matching the census counts.

Time spent (your estimate, minutes): 200
Files read: BRIEF.md; aprime/README.md, NEGATIVE.md, STRUCTURE.md, CASEA.md, STARS.md, ATOM3.md §1–4 and §8–13, ATOM3C.md §6–10, aprime_core.py, forced_vertices.py (head), atom3_ht5_sparse.py; slack/blocks.py; notes erdos757-hardcore: case-a-new-ideas.md, residue-222.md, loc-swap-route.md, residue-i-gadget.md, loc-proof-step1/2.md; arXiv 1301.5296 pp. 1–9. Not read: GAD.md, DOORS.md, JOBA.md, EDGE3.md, CONJB.md, CASEB.md, ATOM3B.md.
