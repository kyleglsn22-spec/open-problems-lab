# Job (a): edge-critical, degree-2 moves and small edge cuts (notes 757-23)

These statements come from on-call answers 26–30 (2026-11-30) of the internal idea seat (a fresh seat that took over
from the one behind 757-20 and 757-22), in exchange with the A′ proof thread. The idea seat wrote the hand proofs; the
proof thread ran the data checks (scripts below). The sections below are the idea seat's text, lightly edited.
Notation as in `README.md`, `CONJB.md` and `CASEB.md`. "Job (a)": a smallest T\* counterexample H that is leafless
with no cut vertex (README Theorem 6); s = s(H) ≤ 0. **Standing choice: H is least in (n, m)** (lexicographically).
Lemma EC needs this; everything else needs only minimality in n.

## Status labels

- **Proved by hand (unaudited until this PR's audit):** Lemma EC; Lemma D2; the gain bookkeeping; Lemma D2-T
  (modulo Lemma 11); Lemma CUT2; Theorem CUT (pieces CUT1, CUT-shared, CUT2-mixed, CUT2-mixed with p1 ∈ Q2).
- **Sketch only:** the "s(H) = 0 and s(H') = 1 with an unblocked D2 move" remark at the end of D2-T.
- **Data only:** everything in the data section (exact +1 for D2, the R3 negative result, NEST and cut statistics).

**Consequence.** With F3 (the leaf-case target of `CONJB.md`) below H, Theorem CUT says H has no partition with an
edge inside each side and at most two crossing edges. So job (a) reduces to **atoms**: leafless, no cut vertex, no
nontrivial cut with ≤ 2 crossing edges. The known atoms of slack ≤ 1 in the near-tight log are 2 classes at 10
points, 180 at 12 points and the nine 14-point blocks; no slack ≤ 1 atom occurs above 14 points there. Slack-2 atoms
do occur at 17 points, so "an atom above 14 points has slack ≥ 2" is the remaining claim.

## 1. Lemma EC (edge-critical)
For every edge g of H: τ(H − g) = τ(H) − 1, s(H − g) = s + 8, and the three points of
g are forced and pairwise non-adjacent in H − g.
Proof. H − g is in Q, has the same n and fewer edges, so T* holds for it. If
τ(H − g) = τ(H) then s(H − g) = s − 1 < 0. So τ drops by one. A minimum transversal of
H − g through a point of g would cover H. Linearity gives non-adjacency. ∎

Equivalent form: for every edge g and every x in g there is a minimum transversal T
of H with T ∩ g = {x}, in which every other edge at x is covered a second time.

CAVEAT. Lemma 9 and Theorem 10 can NOT be applied to H − g: they need T* at n + 1
points. So EC does not by itself give s ≥ −2. What it gives is one language for both
jobs: job (a) is "a forced non-adjacent triple X in L with L + X in Q needs s(L) ≥ 8,
with equality only when L + X is a union of blocks", and job (b)/F3 is the same
statement with L + X not in Q and the bound 7.

## 2. Lemma D2 (two adjacent degree-2 points) and gain bookkeeping
Let v, a have degree 2 and share the edge vab. Other edges: vcd and axy ({c,d} and
{x,y} may share one point; b is in neither). Let g be a triple inside
{c,d,x,y} meeting both {c,d} and {x,y}, and H' = (H − {v,a}) + g.
If H' is in Q, then s(H) ≥ −1, and H' is a union of blocks plus at most one further
component, which has slack exactly 1 (and then s(H) = 0).
Proof. Let T' be a minimum transversal of H'. It meets g. If it meets {c,d}, add a
(covers vab, axy). Otherwise it meets {x,y}; add v (covers vab, vcd). So
τ(H) ≤ τ(H') + 1. W(H) = W(H') + 6 + 3 − 1. Hence s(H) ≥ s(H') − 1, and
0 ≤ nb(H') ≤ s(H') ≤ s + 1 ≤ 1. ∎

This is the leafless analogue of Lemma 5, but it lands one unit short: Lemma 5 gains
2, this loses 1, so it gives structure, not a contradiction. In H' the point b has
degree d(b) − 1. If d(b) = 2, b is a leaf of a slack-1 component: exactly the objects
LP and PAIR-E describe (136 known classes, each with one leaf). So job (a) feeds
back into the slack-1 theory already built for job (b).

General bookkeeping for any reduction "delete U, add k new edges on the neighbours,
τ(H) ≤ τ(H') + δ": gain = 3|U| + e(U) − k − 9δ, where e(U) is the number of edges meeting U, and
- gain ≥ 1 and H' in Q: contradiction outright;
- gain = 0: H' is a union of blocks;
- gain = −1: H' is blocks plus one slack-1 component (Lemma D2).
*Remark (heuristic, not used later).* Degree-2 chains alone never reach gain ≥ 1 (a chain of ℓ degree-2 points removes
4ℓ + 1 for about ℓ/2 transversal points). The profitable sets must contain points of
degree ≥ 3 together with the degree-2 points they strand.


Data note (`joba_d2.py`): on all 9 blocks and 1,000 leafless slack-1 classes, every D2 move gives s(H') = s(H) + 1
exactly (τ always drops by exactly 1). Structural gain for small moves is in the data section: no move with
|U| ≤ 2 and ≤ 2 new edges has structural gain ≥ 0.

## 3. Lemma D2-T (triangle shape)
Shared shape: the pairs share a point, c = x. Edges vab, vcd, acy; v, a of degree 2;
g = cdy is the only choice; H' = H − {v,a} + cdy.
Claim. If H' is in Q, then b and c share an edge of H, or d_H(b) + d_H(c) ≤ 5.
Proof. By D2, s(H') ≤ 1 and s(H') ≥ nb(H') ≥ 0.
 - If b and c lie in a common minimum transversal T' of H', then T' covers vab (b),
   vcd and acy (c) and H − {v,a} ⊆ H'. So τ(H) ≤ τ(H') and s(H) ≥ s(H') + 8 > 0.
 - s(H') = 1: Lemma 11 (it does not need connectivity) says that b, c non-adjacent
   in H' and never together forces d_H'(b) + d_H'(c) ≤ 3. Here d_H'(b) = d_H(b) − 1
   and d_H'(c) = d_H(c) − 1 (c loses vcd, acy and gains g). b and c are adjacent in
   H' iff adjacent in H (g does not contain b).
 - s(H') = 0: H' is a union of blocks; Fact P (same block) or independence
   (different blocks) puts b and c in a common minimum transversal. Impossible.
So a triangle on two degree-2 points v, a and a third point c, with b, c non-adjacent
and d(b) + d(c) ≥ 6, is REDUCIBLE unless the move is blocked. ∎

Same argument, disjoint shape, s(H) = −1 (H' a union of blocks): a minimum
transversal of the blocks must avoid the triple (b, c|d, x|y). If b or the fourth
point of {c,d,x,y} lies in a block other than g's, Fact P supplies it. So b and the
fourth point lie in g's block, H' is one block and n(H) = 16, excluded by
enumeration. Hence: with an unblocked D2 move, s(H) = 0 and s(H') = 1.
(Sketch; the routing needs writing out like R3 of README.)


Addendum (from on-call 27, §5):
- The blocks are D2 expansions of 12-point slack-1 classes. So "the triple is
  always achievable at slack 1" is false, and the D2 branch cannot close without
  structure for slack-1 members (why expansion works from 12 points only).
- (Separate remark, not used elsewhere.) D2-T escape is always b ~ c (data). With the edge bcz this is the shape T7:
  pencil at c (cvd, cay, cbz) plus the transversal vab, i.e. F7 minus a line, with
  v, a of degree 2. Count (unaudited): Y = {v,a,b,c}, S = {b,c}:
  e(Y) = d(b) + d(c) − 1, so d(b) + d(c) ≤ 7 + s − nb(H − Y).
- R3 must use STRUCTURAL δ: least δ such that for every X ⊆ N(U) meeting every new
  edge, the edges at U not met by X are covered by δ points of U. Numeric gain on a
  proxy proves nothing about H.

## 4. Two-edge cuts: Lemma CUT2 and Theorem CUT

### Setting

H = smallest T* counterexample: connected, in Q, not a block, s(H) ≤ 0, leafless.
A cut of type (1+2, 1+2): V(H) = K ⊔ R, both sides contain an edge, and exactly two
edges cross, h1 = {p1} ∪ P1 and h2 = {p2} ∪ P2 with p1 ≠ p2 in K and pairs P1, P2 ⊆ R
(P1, P2 may share a point). Every other edge lies inside K or inside R.

Profiles (extra points over the minimum):
 core K:  g1, g2 = 1 if p1 (resp. p2) is forced in K, else 0; g12 = extra needed for a
          transversal of K through both p1 and p2 (0, 1 or 2).
 rest R:  φ1, φ2 = 1 if no minimum transversal of R meets P1 (resp. P2), i.e. both
          points of the pair are forced in R, else 0; φ12 = extra needed to meet both
          pairs (0, 1 or 2).
Then τ(H) = τ(K) + τ(R) + t,  t = min( φ12, g1 + φ2, g2 + φ1, g12 ),
and  s(H) = s(K) + s(R) + 2 − 9t.

### Lemma CUT2

In this setting: s(H) = 0, t = 1, s(K) = 1, s(R) = 6, g1 = g2 = 0, g12 ≥ 1,
φ1 = φ2 = 1. So R is a connected slack-6 member of Q in which all points of
P1 ∪ P2 (at least three) are forced: R is an F3 counterexample. And p1, p2 lie in
no common minimum transversal of K (so by Lemma 11, if K is leafless: p1 ~ p2 or
d_K(p1) + d_K(p2) ≤ 3).

COROLLARY. If F3 holds, a smallest T* counterexample has no cut of type (1+2, 1+2).

Proof. s(K), s(R) ≥ 0 by T*, and s(H) ≤ 0, so t ≥ 1.
Two induced subgraphs of H, both in Q, smaller than H, each with a leaf (so
slack ≥ 1 by T*):
 (DK) H − (K ∖ {p1,p2}) = R plus the pendant edges h1, h2. Its slack is
      s(R) + 8 − 9·min(φ12, 1 + φ1, 1 + φ2, 2).
Slack costs: p_i forced in K gives s(K) ≥ 3 + d_K(p_i) ≥ 4 (d_K(p_i) ≥ 1 since H is
leafless); both forced gives s(K) ≥ 6 (Lemmas 9, 14). A forced pair P_i in R gives
s(R) ≥ 6 (Lemma 9; the two points share h_i in H, so no edge of R).

t = 2. Needs φ12 = g12 = 2 and g1 = g2 = φ1 = φ2 = 1. Then s(K) ≥ 6, and (DK) gives
s(R) + 8 − 18 ≥ 1, s(R) ≥ 11. But s(K) + s(R) + 2 − 18 ≤ 0 gives s(K) + s(R) ≤ 16.
Contradiction.

t = 1. Then s(K) + s(R) ≤ 7, with φ12 ≥ 1, g12 ≥ 1, g1 + φ2 ≥ 1, g2 + φ1 ≥ 1.
 - g1 = g2 = 1: s(K) ≥ 6, so s(R) ≤ 1, so φ1 = φ2 = 0 (a forced pair costs 6).
   (DK): s(R) + 8 − 9 ≥ 1, s(R) ≥ 2. Contradiction.
 - exactly one of g1, g2 is 1, say g1 = 1, g2 = 0: then φ1 = 1, s(K) ≥ 4, s(R) ≥ 6.
   Sum ≥ 10. Contradiction.
 - g1 = g2 = 0: φ1 = φ2 = 1, s(R) ≥ 6, s(K) ≤ 1. If s(K) = 0, K is a union of blocks
   and p1, p2 are co-optimal (Fact P in one block, independence in two), so
   g12 = 0. Contradiction. So s(K) = 1, s(R) = 6, s(H) = 0.
   R connected: the forced points P1 ∪ P2 lie in one component (otherwise the
   components cost ≥ 6 + 3), which has slack 6; any other component has slack 0,
   is a block, and has no crossing edge, against connectivity of H. ∎

### Reading

- The slack-1 data is the shadow of this lemma one level up: every 17/19-point
  slack-1 class is core (slack 1, profile (0,0,1)) + remainder (profile (1,1,1));
  1 + s(R) + 2 − 9 = 1 forces s(R) = 7, the sharp F+ value. A counterexample would
  need the same picture with s(R) = 6, which is F3.
- So job (a) with a 2-edge cut reduces to job (b). What job (a) keeps is the
  ATOMS: no cut vertex and no nontrivial cut with ≤ 2 edges.
- Data: atoms with slack ≤ 1 stop at 14 points (2 at 10, 180 at 12, the 9 blocks),
  but slack-2 atoms exist at 17 points (3,815). So "atoms have slack ≥ 2 beyond 14
  points" is the remaining statement, and it is still the hard core.

### Still to do by hand

Other cut types: (α) mixed, h1 = {p1} ∪ P1 and h2 = Q2 ∪ {r2} with the pair Q2 in K;
(β) both crossing edges through the same core point; (γ) a crossing edge with the
pair on each side counted differently when P1 ∩ P2 ≠ ∅. Same method.

---------------------------------------------------------------------------
### Remaining cut types (on-call 30)

Status: hand proofs, UNAUDITED. Data check of CUT2 (joba_cuts2.py): all 1,308
standard 2-cuts in Q8-free slack-1 classes have s(K) = 1, s(R) = 7, t = 1, pairs
forced, p1, p2 never together. The shape s(K) = 1, s(R) = 6 occurs at slack 0 only
with Q8 (1,486 instances).

Notation: a_G(x) = 1 if x is forced in G, else 0; a_G(P) = 1 if no minimum
transversal of G meets the pair P; a_G(x & P) = extra points needed for a
transversal through x meeting P (0, 1, 2). FD: a forced point of degree ≥ 1 costs
slack ≥ 4. A point of K on a crossing edge has degree ≥ 1 in K, or else H is
disconnected or has a cut vertex (see CUT-shared).

### CUT1 (one crossing edge h = {p} ∪ P, p in K, P in R, an edge on each side)
t = min(a_K(p), a_R(P)), s(H) = s(K) + s(R) + 1 − 9t. t = 1 needs p forced (s(K) ≥ 4)
and P forced (s(R) ≥ 6): s(H) ≥ 2. Impossible. ∎

### CUT-shared (standard type with p1 = p2 = p)
p is a cut vertex of H (it separates K − p from R; K − p is non-empty because K
contains an edge and, if p were isolated in K, H would be disconnected).
Excluded by Theorem 6. ∎

### CUT2-mixed (h1 = {p1} ∪ P1 with P1 in R; h2 = Q2 ∪ {r2} with Q2 in K; p1 not in Q2, r2 not in P1)
(Data: this disjoint case has no instance in the near-tight classes of slack ≤ 2 (`joba_mixed.py`), and {p1} ∪ Q2 is
never an edge there. Every mixed cut in the data is the shared case below.)
t = min( a_K(p1 & Q2), a_K(p1) + a_R(r2), a_K(Q2) + a_R(P1), a_R(P1 & r2) ),
s(H) = s(K) + s(R) + 2 − 9t.
t = 2: p1 and Q2 forced in K and a_K(p1 & Q2) = 2. Put K' = H[K ∪ {r2}] = K plus the
 pendant edge h2. τ(K') = τ(K) + 1, s(K') = s(K) − 5, and p1 is forced in K' (a
 transversal of K' of size τ(K) + 1 through p1 would give a transversal of K
 through p1 meeting Q2 with one extra point, or a minimum one through p1). FD:
 s(K') ≥ 4, so s(K) ≥ 9. By symmetry s(R) ≥ 9. But s(K) + s(R) ≤ 16. ∎
t = 1: s(K) + s(R) ≤ 7.
 - a_K(p1) = 1 and a_K(Q2) = 1: s(K) ≥ 6, s(R) ≤ 1. s(R) = 0 gives blocks, and Fact P
   makes r2 co-optimal with a point of P1, so a_R(P1 & r2) = 0. So s(R) = 1,
   s(K) = 6, and K has the three forced points {p1} ∪ Q2: an F3 counterexample
   (connected, by the component count).
 - a_K(p1) = 1, a_K(Q2) = 0: then a_R(P1) = 1; s(K) ≥ 4, s(R) ≥ 6. Impossible.
 - a_K(p1) = 0: a_R(r2) = 1 (s(R) ≥ 4). If a_K(Q2) = 1, s(K) ≥ 6: impossible. So
   a_R(P1) = 1 and R has the forced points {r2} ∪ P1: symmetric to the first case.
Result: s(H) = 0 and one side is an F3 counterexample, the other has slack 1. ∎

### CUT2-mixed with p1 in Q2 = {p1, q}
t = min( a_K(p1), a_K(q) + a_R(P1), a_R(P1 & r2) ) ≤ 1. t = 1: p1 forced in K
(s(K) ≥ 4; if d_K(p1) = 0 then q is a cut vertex), so s(R) ≤ 3, a_R(P1) = 0,
a_K(q) = 1; p1, q forced and non-adjacent in K, s(K) ≥ 6, s(R) ≤ 1; s(R) = 0 dies by
Fact P; so s(R) = 1. Now H[R ∪ {p1, q}] = R + h1 + h2 has the leaf q and slack
s(R) + 8 − 9 = 0. Contradiction with T*. ∎ (Symmetric case r2 in P1 likewise.)

Step by step (idea seat's re-derivation, on-call 30): (1) t ≤ 1 from the three terms, so t = 1 and p1 is forced in K.
(2) d_K(p1) ≥ 1, else the edges of K and the rest meet only in q, a cut vertex; so s(K) ≥ 4 by FD. (3) s(K) + s(R) ≤ 7
gives s(R) ≤ 3, so P1 is not a forced pair (that costs 6), hence a_K(q) = 1. (4) p1, q are forced in K and share no
edge of K (they share h2), so Lemma 9 gives s(K) ≥ 6 (T* is needed at |K| + 1 ≤ n − 2 points); so s(R) ≤ 1.
(5) s(R) = 0 means blocks, and r2 is co-optimal with a point of P1 (Fact P, or independence across blocks), so
a_R(P1 & r2) = 0, a contradiction; so s(R) = 1 and s(K) = 6. (6) G = H[R ∪ {p1, q}] = R + h1 + h2 is smaller,
τ(G) = τ(R) + 1, W(G) = W(R) + 8, so s(G) = 0, but q is a leaf of G and T* gives s(G) ≥ 1.

### Theorem CUT
(Conditional on F3; the unconditional form is the second sentence.)
Assume F3 for members smaller than H. A smallest T* counterexample H admits no
partition V = K ⊔ R with an edge inside each side and at most 2 crossing edges.
Without F3: any such partition has exactly 2 crossing edges, s(H) = 0, and one side
is an F3 counterexample while the other has slack exactly 1.

So job (a) is reduced to ATOMS: leafless, no cut vertex, 3-edge-connected in this
sense. Data: atoms of slack ≤ 1 are the 2 classes at 10 points, 180 at 12, and the
9 blocks (least cut 3 or 4). Slack-2 atoms exist at 17 points.

## Data and scripts (757-23)

Class sources: the near-tight log (`../tight/results/near_tight_classes.log.gz`) and the cached 12-point class list
(`make_classes_pkl.py 12 classes.pkl`).

- `joba_d2.py` (`results/joba_d2.log`, ~1 min): R1 degree-2 statistics; R2 D2 moves on the 9 blocks and 1,000 leafless
  slack-1 Q8-free classes: s(H') − s(H) = +1 in every test; blocks 114 tests (47 in Q, linearity 64, F7 3), 7 of 9
  blocks with a move in Q; slack-1 25,122 tests (9,463 in Q; linearity 14,543; F7 954; Q8 alone 91; sparsity 47;
  sparsity + F7 24), 997 of 1,000 classes with a move in Q.
- `joba_d2_shapes.py` (`results/joba_d2_shapes.log`, ~1 min): shared-shape moves in Q: b ~ c, or b, c non-adjacent
  with d_H'(b) + d_H'(c) ≤ 3 (slack 1) / always b ~ c (blocks); disjoint shape: the triple of constraints is never
  achievable; the 5 classes with no move in Q are blocked only by linearity.
- `joba_r3.py`, `joba_r3s.py` (`results/joba_r3.log`, `results/joba_r3s_u2.log`): numeric gain-0 moves exist on the
  three 12-point no-move classes, but structural gain ≥ 0 never occurs: none on those 5 classes with |U| ≤ 3, none on
  all 1,009 classes with |U| ≤ 2 (k ≤ 2 new edges). A negative result: job (a) does not fall to small local moves.
- `joba_q56.py` (`results/joba_q56.log`): the 47 block moves land on 14 distinct 12-point slack-1 classes (7 leafless);
  48 of 65 block degree-2 points and 3,714 of 9,475 slack-1 degree-2 points lie in a T7.
- `joba_expand.py` (`results/joba_expand_12.log`, `_17.log`, `_19s.log`): leafless linear D2 expansions of slack-1
  parents. Up to 12 points (225 parents, 269,216 expansions): τ rises in 28, all of them 14-point blocks in Q. From all
  10 seventeen-point parents (62,140) and a sample of 31 nineteen-point parents (280,649): τ never rises. (The
  17- and 19-point parent lists are pickles of the slack-1 Q8-free classes of the near-tight log at 17 points, and of
  every 30th one at 19 points, in the order `pendant_leafpair.near_tight_slack1()` yields them.)
- `joba_nest.py` (`results/joba_nest.log`): every slack-1 class at 17 and 19 points contains an induced connected
  slack-1 core of 10 or 12 points and no induced block; the best core meets the rest in exactly 2 edges at 2 core
  points.
- `joba_cuts.py` (`results/joba_cuts.log`): least nontrivial cuts and atoms; remainder and core profiles of standard
  2-cuts (72 remainder types, all with profile (1, 1, 1); all cores (0, 0, 1)).
- `joba_cuts2.py` (`results/joba_cuts2.log`, ~1 min): Lemma CUT2 one level up: all 1,308 standard 2-cuts of Q8-free
  slack-1 classes have s(K) = 1, s(R) = 7, t = 1, P1 ∪ P2 forced in R, p1 and p2 never together; p1 = p2 never occurs
  at slack ≤ 2; atoms by least cut size.
- `joba_mixed.py` (`results/joba_mixed.log`): in every mixed 2-cut at slack ≤ 2, the attachments share a point
  (p1 ∈ Q2 or r2 ∈ P1), and {p1} ∪ Q2 is never an edge; so the "p1 ∈ Q2" piece of Theorem CUT is the one that carries
  the mixed case.
