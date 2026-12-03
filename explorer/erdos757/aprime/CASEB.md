# Conjecture B, case (B) of Theorem I and the star pieces (notes 757-22)

These statements come from on-call answers 19–24 (2026-11-30) of the internal idea seat, in exchange with the A′ proof
thread. The idea seat wrote the hand proofs. The proof thread ran the data checks (scripts below). The text from
section 1 on is the idea seat's, copied with light edits. **Section 12 lists corrections C1–C8, and they apply to the
sections before it:** read "piece" as in C1, and use 10.2 in place of the FD line in 9.3. Section 9.5 is superseded.
Section 0 of the original (a check of Lemma 14) is omitted, because Lemma 14 is now in `README.md` (757-21, audited).
Notation is as in `CONJB.md` and `README.md`.

## Status labels (C7)

- **Proved by hand (unaudited until this PR's audit):** FD; (B2) dead; (B3) down to (B3′); Lemma SP; Pasch dead;
  the star for s = 3, 4, 5 down to (S-a)/(S-b); PD_s (s ≤ 5); the (B1) regime table; REPLACE;
  the σ formula.
- **Data only** (pieces or hulls up to 12 points):
  - (B1) regimes II–IV are empty;
  - regime (I) is stars only (Conjecture GAD), apart from Pasch, which SP kills. **Now proved in this setting:
    GAD.md §G8 (notes 757-32, the tripod), audited in PR 3920;**
  - (S-b) has no instance.
- **Data at 20 points.** There is no F3 counterexample at 20 points in which H+ has a degree-3 point v with
  H+ − v in Q. (By Lemma V such a base H+ − v has slack 1 and lies in cell (19,16,8).) The base is automatically
  connected (audit: a second component would be a 14-point block plus a 5-point part of slack 1, which is
  impossible). The result relies on the near-tight log being complete for the cell. It covers (A), (B3′) and (S-a) at 20 points.

What remains of the sparsity blocker (under (K1), (K2), c ≠ 14):
- the tight families (A), (B3′), (S-a) at 9k + 2 ≥ 29 points (Conjecture TIGHT-ALL, section 10.3);
- (S-b) with hulls beyond 12 points;
- (B1) pieces beyond 12 points: regime (I) is now settled (stars only, GAD.md §G8); regimes II–IV remain data only.

## 1. Tool FD (forced point with an edge)

If y is forced in a member G of Q (smaller than H) then s(G) ≥ 3 + deg(y), because
τ(G − y) = τ(G) and s(G − y) = s(G) − 3 − deg(y) ≥ 0. So a forced point of degree ≥ 1
needs slack ≥ 4. (Probably already in the notes as part of Lemma 8.)

## 2. Shapes of (B)

Three doors d1, d2, d3, one outside edge each (or a link through two doors).
After the Bridge lemma the possible outsides are:
 (B1) one connected piece R with three one-door links d_i + P_i;
 (B2) one connected piece R with one-door links at d1, d2, and a pendant edge at d3;
 (B3) one connected piece R with a two-door link {d1, d2, y} and a link d3 + P3.
(Leaf + pendant and three pendants are trivial pieces, already dead.)

## 3. (B2) is dead

Put d3 in the transversal: the pendant edge is free (+7) and the piece pays in full.
s(H+) ≥ a_3 + 7 + (s(P+) − 6) ≥ −3 + 7 + 1 − 6 = −1 > −2,
where P+ = R with d1, d2 as leaves, connected, so s(P+) ≥ 1.

## 4. (B3) is dead unless the two links share their outside point

Outside weight is W(R) + 2. Write G3 = R + leaf d3 on P3, G12 = R + edge {d1,d2,y}
(d1, d2 leaves), P+ = both.
 (i)  D'' = {d1}: a_1 + s(G3) − 2 ≤ −2, so s(G3) ≤ 3. s(G3) = s(R) + 4 − 9ε; ε = 0
      gives ≥ 4. So ε = 1: both points of P3 are forced in R, 6 ≤ s(R) ≤ 8.
 (ii) D'' = ∅: a0 + s(P+) − 9 ≤ −2, so s(P+) ≤ 8. P+ = G3 + edge {d1,d2,y}:
      s(P+) = s(G3) + 7 − 9ε''.
      ε'' = 1: y is forced in G3 and s(G3) = s(P+) + 2 ≥ 3, so s(G3) = 3; but y has
      degree ≥ 1 in G3 (R is connected with ≥ 2 points), so FD gives s(G3) ≥ 4.
      Contradiction. Hence ε'' = 0, s(P+) = s(R) + 2 ≤ 8, so s(R) = 6 and a0 = −1.
 (iii) D'' = {d3}: a_3 + s(G12) − 5 ≤ −2, so s(G12) ≤ 6. s(G12) = s(R) + 7 − 9ε';
      ε' = 0 gives 13. So y is forced in R.
So R is connected with slack 6 and forced points P3 ∪ {y}. If y is not in P3 that is
three forced points: a smaller F3 counterexample. Dead.

Remaining: y in P3, say P3 = {y, p}. Links {d1,d2,y} and {d3,y,p}; R has slack 6 and
exactly the forced points y, p.

## 5. The surviving shape (B3') is an explicit family

Profile of R seen from the hull: cost τ(R) if both links are covered, τ(R) + 1
otherwise (y covers both links). The two bare points {y, p} have exactly the same
profile and the same slack 6. So L' = L0 + {d1,d2,y} + {d3,y,p} (R replaced by two
points) has slack 6 with X forced, is sparse, and is smaller unless R = {y, p}.
L' is in Q (audit: F7 and Q8 have minimum degree 2, so the leaf p lies in no copy, hence neither does
{d3, y, p}, and y then has degree ≤ 1 in any copy, so it lies in none either). By
minimality R = {y, p}:

    L = Y + {d1, d2, y} + {d3, y, p},   n = c + 3,  m = c + 1 (L is tight).

Slack 6 forces c ≡ 8 (mod 9): n = 11, 20, 29, ... . Same sizes as (A).
n = 11 is dead by enumeration. n = 20 is in the cell (20, 18, 8), but NOT covered by
the run for (A), because here the degree pattern of H+ is different (p has degree
1, y degree 2, all hull points degree 3).

## 6. Requests

1. Rerun the (19,16,8) extension WITHOUT the degree pattern of case (A): for every
   Q8-free class M of the cell with maximum degree ≤ 3, every point v added with
   three edges on disjoint non-adjacent pairs (any deficient points, any resulting
   degrees ≤ 3), test whether τ rises. That covers (A), (B3') and in fact every F3
   counterexample at 20 points in which H+ has maximum degree 3 and some degree-3
   point v has H+ − v in Q. If a class with a degree-4 point can occur (it cannot
   under K1/K2 on the hull, but can outside the hull), drop the max-degree filter
   on points outside the neighbourhood: simplest is to run all 902 Q8-free classes.
2. For (B1), tabulate on small pieces what the counting leaves: R connected, three
   pairs P1, P2, P3 with
     - s(R + leaves on P_j, P_l) ≤ 6 for each pair of links, so no minimum
       transversal of R meets two of the pairs;
     - s(R + three leaves) ≤ 8.
   If each P_i is hit by some minimum transversal then s(R) ≤ 5; otherwise some pair
   is forced, s(R) ≥ 6. In the first case R has slack ≤ 5 and points u in P_j,
   v in P_l that are each non-forced but never together: by the pair count
   (s(R − u − v) = s(R) + 3 − deg u − deg v ≥ 0) they have degree sum ≤ s(R) + 3 ≤ 8.
   I have no kill for (B1) yet. Data that would help: over connected classes with
   slack ≤ 5 up to 12 points, the non-adjacent non-co-optimal pairs (PAIR-E beyond
   slack 1). If such pairs are rare or leaf-bound, (B1) with free pairs dies.

## 7. Summary of the sparsity blocker after this

Smallest F3 counterexample, sparsity-blocked, K1, K2, c ≠ 14: one of
 (A) L = hull, 9k + 2 points;
 (B1) one outside piece joined by three one-door links;
 (B3') L = hull + {d1,d2,y} + {d3,y,p}, 9k + 2 points.

## 8. After the 20:06 data

### 8.1 The extension test must be "some Z − g is in Q", not "M + r is in Q"

M + r is H+ = L + efx, which is blocked by construction, so it is never in Q. The
question is whether for some edge g of Z = M + r the graph Z − g is in Q (then
L = Z − g is a slack-6 class whose forced triple is g). For the 1,804 survivors of
the τ test please run: for each edge g of Z, is Z − g linear, sparse, F7-free and
Q8-free? Expected answer: never, because when the new edges complete Q8 + alternate
triple (8 points, 7 edges), every single edge removal leaves either Q8 (remove the
alternate triple) or an F7 (remove a Q8 edge; AG(2,3) lemma). But it has to be
checked case by case before "(A) and (B3') dead at 20" is recorded.

### 8.2 PD_s is a lemma for s ≤ 5

Let R be connected in Q with slack s ≤ 5, u, v non-adjacent and never together, not
both forced (automatic for s ≤ 5 when they are non-adjacent, by Lemma 9).
Then τ(R − u − v) = τ − 1 and s(R − u − v) = s + 3 − deg u − deg v ≥ nb(R − u − v).
So deg u + deg v ≤ s + 3, and ≤ s + 2 unless R − u − v is a union of blocks.
Matches the table (max sum = s + 2 at s = 1, 2, 3, 5; 4 at s = 4).

### 8.3 What PD-type counting gives for (B1)

Counting constraints (from oncall-18 formula, a0 ≥ −1, a_d ≥ −3), with s = s(R),
k_i = extra points needed when the two links other than i are uncovered, k = when
all three are:
  s + 8 − 9k_i ≤ 6 and ≥ 1;   s + 12 − 9k ≤ 8 and ≥ 1.
Possible regimes: (I) s ≤ 5, k_i = 1, k = 1;  (II) s = 7, k_i = 1, k = 2 (then all
a_i = −3, c ≡ 3 mod 9);  (III) 11 ≤ s ≤ 14, k_i = 2, k = 2;  (IV) s = 16, k = 3.

Regime (I) in detail. No pair is forced (Lemma 9 needs slack ≥ 6), no minimum
transversal of R meets two pairs, but one extra point lets all three be met.
- R + leaf on P_i has slack s + 4 and has P_j ∪ P_l forced (≥ 3 forced points), so
  s + 4 ≥ 7: s is 3, 4 or 5.
- SIX-POINT COUNT (HEURISTIC, audit: the τ-drop bound δ ≤ 2 below is not proved; used only to shape the
  search, and nothing later depends on it). Delete all points of P1 ∪ P2 ∪ P3 (N of them, 3 ≤ N ≤ 6). A minimum
  transversal of R meets at most one pair, so τ drops by at most 2, and
  0 ≤ s(R − set) = s − 3N − E + 9δ, where E = number of edges of R meeting the set.
  So δ = 2 and E ≤ s + 18 − 3N. For N = 6 (disjoint pairs): at most s ≤ 5 edges of R
  touch the six link endpoints, although each endpoint has degree ≥ 1. So the
  endpoints have degree 1 or 2 in R and sit on ≤ 5 edges, and R minus the six
  points has slack s − E ≤ 3.
- Triple version (HEURISTIC, audit: needs τ(R − {u1,u2,u3}) ≥ τ − 1, not proved; not used later): u_i in P_i pairwise non-adjacent gives deg u1 + deg u2 + deg u3 ≤ s.

So in regime (I) the piece is "a near-tight core (slack ≤ 3) plus six endpoints on at
most five edges". That is a small search.

### 8.4 Request

Direct search for (B1) pieces, all four regimes: connected R in Q up to 12 points
(or 13), three pairs P1, P2, P3 (each pair non-adjacent, pairs distinct), such that
 - no minimum transversal of R meets two different pairs;
 - s + 8 − 9k_i ∈ [1, 6] for each i and s + 12 − 9k ∈ [1, 8].
List survivors by regime with (s, N, E, degrees of endpoints). If regime (I) is empty
up to 12 points and the core-plus-endpoints shape explains why, that is the next
lemma to write. Regime (II) needs R slack 7 with enough forced points; (III), (IV)
need slack ≥ 11.

## 9. The 14 survivors of the (B1) search (answer to 20:12)

### 9.1 Lemma SP (sparsity across the hull)

L is tight on the hull S0 (c − 1 edges on c + 1 points). If U is a set of outside
points containing the outside pairs of t link edges, then S0 ∪ U carries at least
(c − 1) + e(U) + t edges, so sparsity of L gives

    e(U) ≤ |U| − t.

For a (B1) piece, t = 3: e(R) ≤ |R| − 3, and the same for every subset of R
containing the three pairs.

### 9.2 Pasch (s = 4, N = 6) dies by SP

Pasch has 4 edges on 6 points, and 4 > 6 − 3. So hull + Pasch + three links is not
sparse. More generally no (B1) piece can be tight (SP still allows e = |R| − 3; audit correction).

### 9.3 The star (s = 5, pairs {y, x_i}) dies by replacement, unless the doors are collinear

In regime (I) with a common point y: y meets all three pairs, so y is forced in R,
and FD gives deg_R(y) ≤ 1 (5 ≥ 3 + deg y + 1), as in your example.
Profile of R (extra points needed, by set of covered doors): none covered 1 (take y);
one covered 1; two covered 0; all covered 0.
Gadget G0: the four points y, x1, x2, x3 with the single edge x1x2x3 (y isolated).
τ(G0) = 1, W = 13, slack 4. Its profile is the same: none covered: {y, x1}, +1;
one covered: {x_j, x_l}, +1; two covered: {x_l}, 0; all covered: 0.
Replace R by G0: L' = L0 + x1x2x3 + the three links. Same profile, so X stays forced
and s(L') = 6 − s(R) + s(G0) = 6 − 5 + 4 = 5. L' is connected, linear, sparse
(SP holds with equality: 1 = 4 − 3), and smaller. Three forced points at slack 5
contradict Theorem 10, PROVIDED L' is in Q.
- Q8: none through the new part. Every Q8 edge contains exactly one twin, and each
  x_i lies on only two edges (its link and x1x2x3) with degree 2, so it would need
  both; x1x2x3 would then need a twin among the x_i, which have degree 2. So no Q8
  uses an x_i, hence none uses a link or y.
- F7: a copy through x1x2x3 must use both edges at each x_i, so it contains y and
  the three links (a pencil at y with pairs {d_i, x_i}); the second transversal is
  then d1 d2 d3. So L' contains F7 exactly when d1 d2 d3 is an edge of L.
Conclusion: the star is dead unless the three doors form an edge of L.

### 9.4 General principle (worth stating as a lemma)

REPLACE. In a smallest F3 counterexample, an outside piece R cannot be exchanged for
a gadget G on fewer points with the same profile (up to a constant), W(G) − 9τ(G)
≤ W(R) − 9τ(R), and the result in Q. If the inequality is strict the contradiction
is with Theorem 10 (slack < 6); if equal, with minimality. Bridge lemma and (B3')
are instances.

### 9.5 State of (B1)

Up to 12-point pieces: nothing survives except the star with collinear doors.
Open: (B1) with larger pieces; star with d1 d2 d3 an edge. For the latter note the
structure in L itself: a pencil at y with pairs {d_i, x_i} and the transversal
d1 d2 d3, i.e. F7 minus a line, sitting across the hull boundary, with the doors
of circuit-degree 2 each already on d1 d2 d3 and one more circuit edge.

Suggested next check: in regime (I) generally, the profile is one of very few
shapes (single free; two pairs cost 1; three pairs cost 1 or... by the search only
N = 6 "Pasch-like" and N = 4 "star"). For N = 5 (two pairs share a point) and N = 6
find the minimal gadgets by a small search over ≤ 8 points allowing DISCONNECTED
gadgets with isolated points (the connected search missed G0). If each profile
shape has a gadget of slack ≤ 3 obeying SP, regime (I) is dead outright by REPLACE
(regime (I) needs s(R) ≥ 3, and a strictly smaller-slack gadget contradicts
Theorem 10; equal slack contradicts minimality once R is bigger than the gadget).

## 10. After the gadget data (20:14)

### 10.1 Gap in the (B1) piece search: pieces need not be connected as hypergraphs

A piece is connected only after its link pairs are added as edges. G0 (y isolated,
edge x1x2x3) is itself a legitimate piece. The 12-point search ran over connected
classes, so it missed every piece with an isolated endpoint or several components.
The 8-point gadget search does cover them: up to 8 points the only regime-(I)
pieces with slack ≤ 5 are stars (N = 5 needs ≥ 6, N = 6 needs ≥ 7, N = 3 none).
Request: rerun the (B1) search up to 12 points over classes that become connected
when the three pairs are added (components each containing an endpoint), all four
regimes.

### 10.2 The star, by slack of R (regime (I) needs s = 3, 4 or 5)

y is forced in R, so s(R) ≥ 3 + deg_R(y) + s-lower-bound of R − y (FD).
- s = 3: y isolated and R − y is a union of blocks. By Fact P (same block) or
  independence (different blocks) two of the x_i lie in a common minimum
  transversal. Impossible.
- s = 4: REPLACE with G0 (slack 4, equal) gives a smaller counterexample unless
  R = G0, provided the swapped graph is in Q, i.e. d1 d2 d3 is not an edge. And if
  R = G0 then d1 d2 d3 is not an edge anyway (else L itself contains F7).
  So here R = G0 exactly: L = hull + points y, x1, x2, x3 + edge x1x2x3 + links
  {d_i, y, x_i}. L is tight on all n = c + 5 points and slack 6 forces c ≡ 6 mod 9:
  n = 11, 20, 29. Dead at 11 (enumeration) and at 20 (the degree-free extension
  run: H+ has maximum degree 3 here), modulo a degree-3 point v with H+ − v in Q.
  [If s = 4 and d1 d2 d3 is an edge with R ≠ G0: falls under the collinear-door
  residue below.]
- s = 5: REPLACE gives slack 5, contradiction, unless d1 d2 d3 is an edge of L.

So the star leaves: (S-a) the explicit tight family above, sizes 9k + 2;
(S-b) stars with collinear doors.

### 10.3 Pattern

Every surviving shape of the sparsity blocker so far is tight on all of L with
9k + 2 points: (A), (B3'), (S-a). Natural conjecture:

TIGHT-ALL. A smallest sparsity-blocked F3 counterexample is tight (m = n − 2), hence
has 9k + 2 points. Then "F3 at 20 points" (done, modulo the degree-3 caveat) and
"F3 at 29 points" (needs cell (28,25,12)) would be exactly the cases to check, and
since H has ≥ 29 points and L = H − {u,a,b} has ≥ 26, the first relevant size is 29.

### 10.4 Conjecture GAD (what would finish regime (I))

A piece with the regime-(I) profile (each pair hit by a minimum transversal, no two
pairs together, one extra point hits all) has slack ≥ 4 if N = 4, ≥ 6 if N = 5,
≥ 7 if N = 6, and does not exist for N = 3. True up to 8 points. With it, regime (I)
is the star only.

### 10.5 Door-edge check

Yes, please run it, but on the enumerated K1-circuits (all circuits up to 12 points
with Z − g in Q for some g and X forced there), not only the 775 C-cases: do the
three doors ever form an edge of the circuit? If d1 d2 d3 = g0 is a circuit edge and
Z − g0 is in Q, then by the exchange lemma Z − g0 gives another counterexample whose
forced triple is the doors themselves, each then of degree 2 (one circuit edge, one
link), with all three links through the same point y. That is a very rigid shape
and may simply not occur.

## 11. Stars with collinear doors (S-b): what to test (answer to 20:17)

GAD holds to 12 points with the disconnected rerun, so regime (I) = stars, and (B1)
regimes II–IV are empty to 12 points. Residue of the whole sparsity blocker:
tight families (A), (B3'), (S-a) at 9k + 2 points, and (S-b).

For (S-b) the piece only enters through its profile: cost 1 if at most one door is
in the transversal, 0 if two or three are, and W − 9τ of the piece equal to
s(R) + 3 with s(R) = 4 or 5. Q-membership of the piece is irrelevant for computing
τ and slack. So for a hull circuit Z with door edge d1d2d3, let

    σ(Z) = slack of the (non-Q) graph Z + G0 + three links
         = max( max_i a_i − 2,  max_{i<j} a_ij + 7,  a_123 + 7 ).

A star counterexample on Z with s(R) = 4 needs σ(Z) = −2; with s(R) = 5 it needs
σ(Z) = −3. Because d1d2d3 is an edge of Z, every transversal of Z contains a door, so
a0 = max_i a_i ≥ −1 (C0), hence σ ≥ −3 always, and:
 - σ = −3 needs a0 = −1 and no minimum transversal of Z through two doors... more
   precisely a_ij ≤ −10 for all pairs;
 - σ = −2 needs a0 = −1 or 0... i.e. max_i a_i ≤ 0 and a_ij ≤ −9.

Test (cheap, decisive on the 62 circuits): compute a_i, a_ij, a_123 and σ(Z).
If σ(Z) ≥ −1 for all 62, then (S-b) has no instance with hull up to 12 points.
Then additionally, where σ ≤ −2, check the real condition: with X = some circuit
edge g ≠ d1d2d3 such that Z − g is in Q, are the points of g forced in
(Z − g) + G0 + links (computed as a hypergraph, ignoring Q)?

Hull-side facts for a proof attempt: Y0 = Z − d1d2d3 has τ = τ_Z − 1 (the other value
gives slack a0 − 1 < 0), so by the exchange lemma the doors are forced in Y0; they
are leaves of Y0; and s(Y0) = a0 + 8 = 7 when a0 = −1. So Y0 is a tight graph with
three forced leaves at the sharp slack 7. (S-b) asks for such a Y0 in which, in
addition, no minimum transversal of Y0 + d1d2d3 uses two of the leaves. I do not
have a hand argument against that yet.

## 12. Corrections to sections 2–11 before write-up (self-review, 20:25 UTC)

I re-derived every step. Statements stand; these points need fixing in the text.

C1. Definition of a piece (affects sections 2, 3, 4, 8, 9). A piece is a connected
    component of the outside when link pairs are counted as edges. As a hypergraph
    R may be disconnected and may have isolated points. Wherever I wrote "R is
    connected" read "connected in that sense". Consequences used:
    - R plus leaves for its uncovered links is connected as a hypergraph only if
      at least ... (not needed); what is needed is that it has a non-block
      component, which holds whenever at least one leaf is attached. So slack ≥ 1.
    - "three forced points at slack 6 in R ⇒ smaller F3 counterexample" when R is
      disconnected: by components the total is ≥ 9 (1+1+1), ≥ 9 (2+1, using Lemma 9
      and FD) or the component with all three has slack 6 and is a connected
      smaller counterexample. Same conclusion.
C2. Section 4 (ii): "y has degree ≥ 1 in G3 because R is connected with ≥ 2 points"
    should read: y has degree ≥ 1 in G3 because either y lies on an edge of R, or
    y is in P3 (then it lies on the leaf edge), or else y is isolated and not in P3,
    in which case {d1,d2,y} is a one-link piece on its own (a trivial leaf piece),
    not part of a (B3) piece.
C3. Section 8.3, "s + 4 ≥ 7": if R + leaf is disconnected the bound still holds
    component-wise (9, 8, or 7).
C4. Section 9.3, FD line: "deg_R(y) ≤ 1" should be "s(R − y) = s(R) − 3 − deg_R(y) ≥ 0";
    the cases are spelled out correctly in section 10.2. Use 10.2.
C5. Section 9.5 is superseded by sections 10 and 11 (it predates the disconnected
    rerun).
C6. Section 9.3 sparsity of the swapped graph L': full check. For S with old part S_o
    and containing y and j of the x_i: new edges inside S number at most j + [j = 3],
    new points 1 + j, so e(S) ≤ e(S_o) + j + [j=3] ≤ |S_o| − 2 + j + 1 = |S| − 2.
    (Without y no link is inside S.) So L' is sparse.
C7. Status labels. PROVED by hand (unaudited): Lemma 14 check, FD, (B2), (B3) down
    to (B3'), SP, Pasch, star for s = 3, 4, 5 down to (S-a)/(S-b), PD_s, the regime
    table, REPLACE, the σ formula (the six-point count is heuristic, see 8.3). DATA ONLY (≤ 12-point pieces
    or hulls): (B1) regimes II–IV empty; regime (I) = stars (GAD; now proved, GAD.md §G8); (S-b) has no
    instance; (A), (B3'), (S-a) dead at 20 points. Each of the last three also
    depends on a degree-3 point v of the hull with H+ − v in Q (K1 at v).
C8. The 20-point statement should say: "no F3 counterexample at 20 points in which
    H+ has a degree-3 point v with H+ − v in Q" (v then lies on the obstruction; the
    base H+ − v is in cell (19,16,8) by Lemma V). It is not restricted to (A),
    (B3'), (S-a), and it does not need maximum degree 3 (the rerun dropped that).

## Data and scripts (757-22)

Several scripts read a cached class list `classes.pkl`. This is a pickle of `forced_vertices.enumerate_classes()`
at NMAX = 12: all 118,969 connected Q8-free members of C up to 12 points, the same enumeration as
`results/forced_vertices_12.log`, about 55 minutes. `make_classes_pkl.py 12 classes.pkl` writes it.

- `conjb_ext20.py 19,16,8` (`results/conjb_ext20.log`, about 2.5 minutes). Cell (19,16,8) has 902 Q8-free classes.
  Over every triple of disjoint pairs, each not inside an edge:
  - τ rises in 1,804 choices;
  - in none of them is M + r, or any M + r − g, in Q;
  - every one of them fails sparsity and contains F7 and Q8.
- `conjb_b1_search.py 12 classes.pkl` (`results/conjb_b1_search_12.log`, 27 s). Connected pieces:
  - regimes II–IV have no survivors;
  - regime (I) has 14: Pasch at s = 4, and 13 stars at s = 5 with N = 4.
- `conjb_b1_union.py 12 classes.pkl` (`results/conjb_b1_union_12.log`, 7 s). Pieces that are disconnected as
  hypergraphs (2 to 4 components, isolated points allowed):
  - regimes II–IV have no survivors;
  - regime (I) has 4, all stars, including G0 itself.
- `conjb_gadgets.py 8` (`results/conjb_gadgets_8.log`, 23 s). Least-slack regime-(I) gadgets on ≤ 8 points, obeying
  SP. The least slack per shape is: star 4 (G0), N = 5: 6, N = 6: 7. The triangle shape has no gadget.
- `conjb_dooredge.py classes.pkl` (`results/conjb_dooredge.log`). Circuits whose three doors form an edge:
  62 up to 12 points, all with (K1) on Z.
- `conjb_sb.py classes.pkl` (`results/conjb_sb.log`). σ for those 62. The formula agrees with a direct computation in
  62 of 62. The least σ is 0, so (S-b) has no instance with a hull up to 12 points.
- `pair_e_slack.py 12 classes.pkl` (`results/pair_e_slack_11.log`, `_12.log`). Non-adjacent, non-co-optimal pairs at
  slack 2–5. Their degree sum is ≤ s + 2, as PD_s says. Only certain n occur for each slack up to 12 points.
