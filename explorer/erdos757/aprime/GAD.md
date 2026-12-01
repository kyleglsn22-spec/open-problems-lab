# Conjecture GAD: partial results (notes 757-27)

Status: hand arguments plus finite block checks. **Regime (I) is the star only (G8, notes 757-32, idea credit: the
idea seat's tripod).** In the CONJB/CASEB hull setting (Lemma SP, T\* up to |R| + 4 points, s(R) ≤ 5 from CASEB §8.3),
N = 5 and N = 6 do not occur in regime (I). This is what CASEB §10.4 says GAD is needed for. It is not GAD as a
statement about arbitrary gadgets outside that setting. Sections G2–G7 are earlier partial results, kept for the record.

## Setting (from `CASEB.md` §8.3 and §10.4)

- A (B1) piece is R, with three distinct marked pairs P1, P2, P3. No pair lies inside an edge. R may be disconnected
  as a hypergraph (CASEB §12, C1), and it is smaller than the F3 counterexample it sits in, so T\* (in the form
  s ≥ nb) and A′ hold for every member of Q with at most |R| + 1 points.
- **Regime (I).** Each pair meets some minimum transversal of R. No minimum transversal meets two pairs. Some
  transversal of size τ(R) + 1 meets all three. Call such a transversal an *A3 transversal*.
- CASEB §8.3 shows regime (I) needs 3 ≤ s(R) ≤ 5.
- N is the number of points in P1 ∪ P2 ∪ P3.
- **GAD** says: N = 3 is impossible; a star (N = 4) needs s ≥ 4; N = 5 needs s ≥ 6; N = 6 needs s ≥ 7. So GAD for
  N = 5 and N = 6 says those shapes do not occur in regime (I) at all.
- Data so far: GAD holds for pieces up to 12 points (CASEB §11), and the least-slack gadgets on at most 8 points are
  7 (N = 6), 6 (N = 5) and 4 (star) (`conjb_gadgets.py`).

## G1. Shapes (proved)

- A point lying in two pairs is forced in R: every minimum transversal through it would meet two pairs.
- **N = 3 is impossible.** The pairs form a triangle, so every point lies in two pairs and is forced. Then no
  minimum transversal meets P1.
- **N = 4 means a star.** Three distinct pairs covering 4 points form a star or a path a–b, b–c, c–d. In the path,
  b and c are forced, so no minimum transversal meets {b, c}.
- **N = 5** is always two pairs sharing one point plus a disjoint pair, {a,b}, {b,c}, {d,e}. The shared point b is
  forced in R, so FD gives s(R) ≥ 3 + d_R(b).

## G2. The two-pair join (proved)

For two disjoint pairs P_i and P_j, let R^{ij} = R + w + {w ∪ P_i, w ∪ P_j}, with w a new point.

**Lemma J.** τ(R^{ij}) = τ(R) + 1, so s(R^{ij}) = s(R) + 3 + 2 − 9 = s(R) − 4.

*Proof.* R^{ij} is linear: the pairs are disjoint and lie inside no edge. A minimum transversal of R plus w covers
R^{ij}. Suppose T covers R^{ij} with |T| = τ(R). If w ∈ T, then T − w covers R with τ(R) − 1 points, which is
impossible. If w ∉ T, then T is a minimum transversal of R meeting both P_i and P_j, which regime (I) forbids. ∎

Sanity check: on the three slack-7 N = 6 gadgets of `conjb_gadgets_8.log`, all three joins have slack 3 = 7 − 4.

**Hypothesis (J-Q).** The joins R^{ij} that we use are in Q (linear, sparse, F7-free, Q8-free). They are linear
automatically. Sparsity fails exactly when R has a tight set S (e[S] = |S| − 2) containing P_i ∪ P_j. F7 or Q8
could pass through w, which has degree 2. **J-Q is not proved.** It is the main gap in this note.

**Corollary J.** Under J-Q, s(R) ≥ 4 for N ∈ {5, 6}. If s(R) = 4, every component of every join is a block.

*Proof.* R^{ij} has |R| + 1 points, so T\* applies: 0 ≤ nb(R^{ij}) ≤ s(R) − 4. Slack 0 forces nb = 0. ∎

## G3. Slack 4 is impossible, given J-Q (proof plus finite check)

**Proposition S4.** Let N ∈ {5, 6} and s(R) = 4. If the joins on the disjoint couples of pairs are in Q, there is a
contradiction.

*Proof.*
1. Fix a disjoint couple, P1 and P2. By Corollary J, R^{12} is a union of blocks. Let B be the block that contains
   w. Then w has degree 2 in B, and its two edges are w ∪ P1 and w ∪ P2.
2. Every other component of R^{12} is a component of R, so it is a 14-point block.
3. Take the other disjoint couple that uses P3. For N = 6 this is P1 with P3. For N = 5, with P2 and P3 sharing a
   point, it is also P1 with P3. Its join R^{13} is a union of blocks too.
4. The component of R^{13} that contains w includes w, the component of R holding P1, and every component meeting
   P3. If P3 met a 14-point block of R, that component would have more than 14 points. So P3 lies in G = B − w.
5. That component is then w plus some components of G that cover P1 ∪ P3. It is a block, so it has exactly 14
   points. So it is all of G, and G + w ∪ P1 + w ∪ P3 is a block.
6. `gad_s4_blocks.py` checks every block B, every degree-2 point w of B, and every admissible P3 in G = B − w
   (1,282 choices for N = 6, 1,874 for N = 5). In none of them is the second join a block: it never even has slack 0.
7. As an independent check, the regime-(I) profile also fails on G in every case. Because R is G plus whole blocks,
   the profile of R equals the profile of G.

So s(R) = 4 is impossible. ∎

See G7: J-Q is needed here only against F₇ and Q8 copies through w, because one join in Q already suffices and
sparsity blocks at most one join.

Log: `results/gad_s4_blocks.log` (9 s).

## G4. What slack 5 must look like, given J-Q (proved, conditional)

Let N = 6 and s(R) = 5. Assume the three joins, and the graphs R^{ij} + (pendant edge on P_k) used below, are in Q.

**Extra hypothesis for G4 (audit fix).** Step 3 applies Lemmas 9 and 14 to R^{ij} + (pendant edge on P_k), which has
|R| + 3 points. Those lemmas need T\* for every member of Q with at most |R| + 4 points, more than the |R| + 1 granted
in the Setting. G4 assumes this larger range explicitly. Whether the F3 context supplies it depends on how far R sits
below the smallest T\* counterexample, and that is not checked here.

1. **No forced points in the joins.** Each R^{ij} has slack 1. A forced point would give its component slack at
   least 3 (the single-vertex fact in the first bullet of Lemma 8), and blocks have no forced points (Fact P). So every point of R lies in a minimum transversal of
   R, or in a (τ(R)+1)-transversal of R that meets P_i and P_j.
2. **Almost every point lies in a minimum transversal.** In R^{ij}, w shares an edge only with the points of
   P_i ∪ P_j. A minimum transversal of R^{ij} through w is w plus a minimum transversal of R. By Lemma 11 applied
   to w and x (d(w) = 2), every point x outside P_i ∪ P_j with degree at least 2 in R lies in a minimum transversal
   of R. Running over the three couples covers every pair point too, so every point of R of degree at least 2 lies
   in a minimum transversal of R.
3. **Almost every pair point lies in an A3 transversal.** Add to R^{ij} a pendant edge on P_k with a new point u.
   Then τ stays τ(R) + 1 (take w plus a minimum transversal of R meeting P_k), so the slack is 1 + 3 + 1 = 5.
   - A minimum transversal through a point x of P_i ∪ P_j cannot contain w, because the rest would be a minimum
     transversal of R meeting two pairs.
   - It cannot contain u either: removing u would leave τ(R) points covering R^{ij}, but τ(R^{ij}) = τ(R) + 1 by
     Lemma J. So it is an A3 transversal.
   - Hence every point of P_i ∪ P_j that lies in no A3 transversal is forced there.
   - By Lemmas 9 and 14, slack 5 allows at most one forced point.
   - Over the three choices of k, at most one of the six pair points lies in no A3 transversal.

None of 1–3 is a contradiction. Slack 5 is the remaining case for N = 6. For N = 5 the analogue of G4 uses the two
joins on {a,b},{d,e} and {b,c},{d,e}, and also FD at the forced point b (d_R(b) ≤ 2). It is not written out here.

## G6. Three pendant edges: s ≥ 4 for every regime-(I) shape, without J-Q (proved)

**Lemma P3.** In regime (I), whatever the shape (N = 4, 5 or 6), s(R) ≥ 4. This uses F3 for members of Q with at most
|R| + 3 points, and T\* up to |R| + 4 points. Both hold in the CONJB/CASEB setting. There L = H⁺ − efx, the piece R
lies outside the hull S0, and |S0| = c + 1 ≥ 4, so |L| ≥ |R| + 4. F3 holds below the smallest F3 counterexample, whose
L-part has at least |R| + 4 points. T\* up to |R| + 4 ≤ |L| comes from the ambient hypothesis that T\* holds below
the T\* counterexample, which is larger than L.

*Proof.*
1. Let R⁺ = R + z1 ∪ P1 + z2 ∪ P2 + z3 ∪ P3, with z1, z2, z3 new points.
2. R⁺ is in Q, with no hypothesis:
   - It is linear: each pair lies in no edge of R, and two pendant edges share at most the common point of their pairs.
   - It is sparse: each new point brings exactly one edge.
   - It has no F₇ or Q8: every point of F₇ and of Q8 has degree at least 2, and the z_i are leaves.
3. R⁺ is connected, because a piece is connected once its pairs are counted as edges (CASEB §12, C1).
4. τ(R⁺) = τ(R) + 1. An A3 transversal covers R⁺. A cover of size τ(R) that avoids the z_i would be a minimum
   transversal of R meeting all three pairs. One that uses some z_i would leave fewer than τ(R) points to cover R.
5. So s(R⁺) = s(R) + 3·4 − 9 = s(R) + 3.
6. Each z_i is forced in R⁺. A (τ(R)+1)-cover through z_i must cover R and meet the other two pairs with τ(R) points,
   so it would be a minimum transversal of R meeting two pairs.
7. So R⁺ is connected, has at least three forced points, and has fewer points than the F3 counterexample.
   Theorem 10 and F3 below then give s(R⁺) ≥ 7, so s(R) ≥ 4. ∎

Consequences.
- CASEB §8.3 had 3 ≤ s ≤ 5, from a single leaf. Now regime (I) needs s ∈ {4, 5}.
- The **star part of GAD (s ≥ 4) is proved**. With G1 (N = 3 impossible), GAD is now open only for N = 5 and N = 6.
- Corollary J (s ≥ 4) no longer needs J-Q. J-Q is still used in G3 to kill s = 4 (reduced by G7 to F₇/Q8 through w), and in G4.
- The same pendant trick with only two pairs gives R + z1 ∪ P_i + z2 ∪ P_j with τ + 1 and slack s − 1, again in Q
  with no hypothesis. At s ∈ {4, 5} that is slack 3 or 4. By Lemma 8 and Lemmas 9/14, at most one point is forced
  there, even if the graph is disconnected.
  - As in G4.3, a point of P_k is forced there exactly when it lies in no A3 transversal. A cover through it either
    avoids z_i and z_j, and is then an A3 transversal, or contains one of them, which would leave a minimum
    transversal of R meeting two pairs.
  - So, unconditionally, at most one point of each pair misses every A3 transversal.

## G7. Slack 4: J-Q reduced to F₇/Q8 through the join point (proved)

Setting as in G3: regime (I), N ∈ {5, 6}, s(R) = 4. The pieces sit in the CONJB/CASEB hull setting, so Lemma SP
holds: no subset of R that contains all three pairs is tight.

**Lemma G7a (one join is enough).** If some join R^{ij} on a disjoint couple lies in Q, there is a contradiction.

*Proof.*
1. As in G3 steps 1–2, R^{ij} has slack 0, so it is a union of blocks. The block B containing w has w of degree 2,
   with edges w ∪ P_i and w ∪ P_j. R = G ∪ (other blocks), with G = B − w.
2. Let P_k be the third pair. Suppose P_k has a point y in another block C. Take a minimum transversal of R meeting
   P_i (regime (I)). Replace its part in C by a minimum transversal of C through y, which exists because blocks have
   no forced points. The result is a minimum transversal of R meeting P_i and P_k, which regime (I) forbids.
3. So P_k ⊆ G. Because R is G plus whole blocks, the profile of R equals the profile of G.
4. `gad_s4_blocks.py` (check (a), "profile ok") shows the regime-(I) profile fails on G for every block B,
   degree-2 point w and admissible P_k: 1,282 choices for N = 6 and 1,874 for N = 5. ∎

So G3 never needed the second join. Its "both joins slack 0" check is a second, independent kill.

**Lemma G7b (sparsity blocks at most one join).** Among the joins on disjoint couples (three for N = 6, two for
N = 5), at most one fails sparsity.

*Proof.*
- A join R^{ij} fails sparsity exactly when R has a tight set S_ij ⊇ P_i ∪ P_j. The new point w adds 2 edges and
  1 point.
- Any two disjoint couples share a pair. For N = 6 the couples are 12, 13, 23. For N = 5 they are (ab, de) and
  (bc, de). So two blocking sets A and B meet in at least two points.
- Then e(A ∪ B) ≥ e(A) + e(B) − e(A ∩ B) ≥ (|A| − 2) + (|B| − 2) − (|A ∩ B| − 2) = |A ∪ B| − 2. So A ∪ B is a tight
  set containing all three pairs, which contradicts SP. ∎

**Corollary G7.** s(R) = 4 is impossible unless every join on a disjoint couple that passes sparsity contains a copy
of F₇ or Q8 through w. For N = 6 at least two joins pass sparsity; for N = 5 at least one does. So **J-Q is now
needed only for F₇ and Q8**, not for sparsity.

**Shape of an F₇ blocker.** In F₇ = {012, 034, 056, 135, 246}, w must be a degree-2 point. Up to symmetry, w = 1,
and its edges 012 and 135 are w ∪ P_i and w ∪ P_j. Name the pairs so that P_i = {a, b} is the one through the
degree-3 point 0 of the copy, and P_j = {c, d}. Then R contains the three edges acx, ady and bxy for some points
x, y. One point of P_i lies on an edge with each point of P_j. A Q8 blocker is similar but larger (w is one of the
six degree-2 points of Q8). Neither is ruled out here.

**Data on the blockers (`gad_f7_gadgets.py`, logs `results/gad_f7_gadgets_8.log`, `results/gad_f7_gadgets_9.log`).**
Over all gadgets of `conjb_gadgets.py` (regime-(I) profile, linear, F₇-free, Q8-free, SP) on at most 9 points, the
joins on disjoint couples were classified.
- N = 5: every join of every gadget is in Q (8,588 labelled gadgets on at most 9 points, counted with repetition).
- N = 6: no join is ever F₇-blocked. Q8 blocks one join in 432 labelled gadgets, all on 9 points with slack ≥ 6.
  Sparsity blocks one join in 144 (on at most 9 points, with repetition). No gadget has every couple join blocked.
- So on these sizes the situation left open by Corollary G7 does not occur, and a blocked join costs slack ≥ 6.
  This is small-size data about gadgets, not about R, and proves nothing about larger pieces.

## G8. The tripod: regime (I) is the star only (proved, plus a finite check; notes 757-32)

Idea credit: the idea seat (on-call answer to the G7 blocker question). Setting as in G6: regime (I), N ∈ {5, 6},
Lemma SP, T\* for members of Q with at most |R| + 4 points, and s(R) ≤ 5 (CASEB §8.3).

Let R⁺⁺ = R + z1, z2, z3 + the edges z1 ∪ P1, z2 ∪ P2, z3 ∪ P3 and the *tripod edge* z1z2z3, with z1, z2, z3 new points.

**Lemma T1.** τ(R⁺⁺) = τ(R) + 2, so s(R⁺⁺) = s(R) + 3·3 + 4 − 18 = s(R) − 5.

*Proof.* An A3 transversal plus z1 covers R⁺⁺, so τ(R⁺⁺) ≤ τ(R) + 2. Let X cover R⁺⁺ with |X| = τ(R) + 1. X meets the
tripod edge, so it contains some z_i.
- If X contains exactly one, say z1, then X − z1 has τ(R) points, covers R, and must meet P2 and P3 (z2 and z3 are not
  in X). That is a minimum transversal of R meeting two pairs, which regime (I) forbids.
- If X contains two or more of the z_i, fewer than τ(R) points are left to cover R. ∎

**Lemma T2.** For N ≥ 5, R⁺⁺ is in Q.

*Proof.*
- *Linear.* The pendant edges are linear as in G6, and the tripod edge meets z_i ∪ P_i only in z_i.
- *Sparse.* Take S ⊆ V(R) and Z′ ⊆ {z1, z2, z3}, and let t be the number of pairs inside S. The edges inside S ∪ Z′
  number at most e[S] + (number of i with z_i ∈ Z′ and P_i ⊆ S) + [Z′ = all three].
  - If |Z′| ≤ 2: when e[S] ≥ 1 this is at most (|S| − 2) + |Z′|. When e[S] = 0 it is at most |Z′|, and any new edge
    needs a pair inside S, so |S| ≥ 2.
  - If |Z′| = 3: the bound is e[S] + t + 1, and we need e[S] + t ≤ |S|. With t ≤ 2 this follows from e[S] ≤ |S| − 2,
    or, when e[S] = 0, from t pairs spanning at least t + 1 points. With t = 3 we need e[S] ≤ |S| − 3, which is
    exactly Lemma SP (when e[S] = 0 it follows from |S| ≥ N ≥ 5).
- *No F₇.* Every point of F₇ has degree at least 2 in F₇. Each z_i has degree 2 in R⁺⁺, so a copy through z_i uses
  both of its edges. Then it uses the tripod edge, so all three z_i, and so all four new edges. That is
  3 + N ≥ 8 points, more than F₇ has. A copy avoiding the z_i lies in R, which is F₇-free.
- *No Q8.* In Q8 = (035)(046)(145)(167)(236)(257), every edge contains a twin (5 or 6), which has degree 3 in Q8.
  The tripod edge has three points of degree 2 in R⁺⁺, so no copy uses it. A copy through some z_i would use both
  edges at z_i, including the tripod edge. So every copy lies in R, which is Q8-free. ∎

(For N = 4 the F₇ count fails: the star with pairs 02, 04, 06 and tripod edge 135 is F₇ itself.)

**Theorem G8.** In the CONJB/CASEB hull setting (Lemma SP, T\* up to |R| + 4 points, s(R) ≤ 5), N = 5 and N = 6
are impossible in regime (I). So a regime-(I) piece is a star.

*Proof.*
1. R⁺⁺ has |R| + 3 points and lies in Q (T2), so T\* applies: 0 ≤ nb(R⁺⁺) ≤ s(R⁺⁺) = s(R) − 5 (T1). With
   s(R) ≤ 5, this gives s(R) = 5 and s(R⁺⁺) = 0. (This also kills slack 4 with no J-Q at all. The bound s ≤ 5 is
   inherited from CASEB §8.3 and not re-derived here. Without it, G8 still gives s ≥ 5 and "star only at s = 5".)
2. R⁺⁺ is connected, since R is connected once its pairs count as edges (CASEB §12, C1). With slack 0 and nb = 0 it is
   a 14-point block B. So |R| = 11, and z1z2z3 is an edge of B whose three points have degree 2 in B.
3. Conversely, R = B − {z1, z2, z3}, with P_i the link pair of z_i, meaning its other edge minus z_i.
4. `gad_tripod_blocks.py` lists every edge with three degree-2 points in every entry of `slack/blocks.py`. There are
   13, in MT and S1–S8; S6 and S9 have none. MT and S5 are the same block up to isomorphism, so this is 12 edges over
   the nine blocks, the same count as JOBA. In all of them the three link pairs span N = 4 points, that is, a star.
   So N ≥ 5 never arises, which is a contradiction. ∎

Remarks.
- In all 13 star cases R does have the regime-(I) profile, with τ(R) = 4 and τ(B) = 6. So the star at slack 5 really
  occurs as a block minus a tripod. This matches the JOBA data (`joba_f123.py`: the 12 all-degree-2 edges of the blocks are
  stars, with s(B − edge points) = 5).
- G2–G7 (joins, J-Q, the F₇/Q8 blockers) are no longer needed for regime (I). The tripod avoids the blockers because
  its new edge has three degree-2 points, which neither F₇ (with N ≥ 5) nor Q8 can absorb.
- Log: `results/gad_tripod_blocks.log` (under a second).

## G9. The tripod on stars, and the collinear-door stars (S-b) (proved; notes 757-33)

Setting as in G8, now with N = 4: the star with pairs {y, x1}, {y, x2}, {y, x3}. Here R⁺⁺ = R + z_i y x_i
(i = 1, 2, 3) + z1z2z3.

**Lemma T3.** T1 holds as stated, so s(R⁺⁺) = s(R) − 5. Moreover, R⁺⁺ is in Q exactly when x1x2x3 is not an edge
of R.

*Proof.*
- T1 uses only the regime-(I) profile.
- *Linear.* The pendant edges pairwise share only y, and the tripod edge meets each of them only in z_i.
- *Sparse.* Use the count of T2. With |Z′| = 3 and t = 3, S contains {y, x1, x2, x3}, and SP gives
  e[S] ≤ |S| − 3. The other cases are as in T2: two star pairs span 3 points.
- *No Q8.* As in T2.
- *F₇.* A copy through some z_i uses all four new edges, as in T2. These cover exactly the 7 points z1, z2, z3, y,
  x1, x2, x3, so the copy has one more edge on these points.
  - That edge avoids the z_i, whose two edges are already used.
  - It avoids y, which already has degree 3 in the copy, the maximum in F₇.
  - So it is x1x2x3.
  - Conversely, if x1x2x3 is an edge of R, then the pencil at y with the transversals z1z2z3 and x1x2x3 is F₇. ∎

**Theorem G9.** In the hull setting, let R be a regime-(I) star.
(a) If x1x2x3 is not an edge of R, then s(R) = 5 and R⁺⁺ is a block. So R is a block minus the three points of an
    edge whose points all have degree 2. These are the 12 cases listed by `gad_tripod_blocks.py`, and all of them do
    have the regime-(I) profile.
(b) So s(R) = 4 forces x1x2x3 to be an edge of R. G0 (CASEB §9.3) is the smallest example.
(c) **Collinear doors.** Suppose the doors form an edge d1d2d3 of L, as in (S-b). Then x1x2x3 is not an edge of R:
    otherwise the pencil at y (the links d_i y x_i) with the transversals d1d2d3 and x1x2x3 is F₇ inside L ∈ Q.
    By (a), s(R) = 5. So **(S-b) at s(R) = 4 is dead**. At s(R) = 5, R is one of the 12 block-minus-tripod pieces,
    and R + links + d1d2d3 is a copy of that block inside L, with the doors in place of z1, z2, z3.

*Proof.* (a) As in G8 steps 1–3, using T3 for Q-membership. (b) is (a) read backwards. (c) is above. ∎

Remarks.
- (S-b) is now: L contains a 14-point block B as a subgraph. The door edge is an edge of B whose three points have
  degree 2 in B, and the rest of L meets B only at the doors. In CASEB's σ language, (S-b) needs σ(Z) = −3. The value
  −2 belonged to s = 4, which is gone.
- (S-a), the case s = 4 with R = G0 and non-collinear doors, is untouched: there x1x2x3 is an edge and the tripod is F₇.
- EDGE3 (`EDGE3.md`) has the same shape read backwards (H = B⁺⁺). G8/G9 do not make its corollary unconditional:
  there R⁺⁺ is the counterexample H itself, so T\* is not available for it.

## G10. (S-b) at slack 5: no small replacement gadget (finite check; notes 757-35)

Setting from G9(c): L ⊇ B, a 14-point block. The rest of L meets B only at the doors D = {d1, d2, d3}, which form an
edge of B, each of degree 2 in B. The 11 points of B − D cost the rest of L 4 extra transversal points if at least two
doors are in the transversal and 5 if exactly one is (no transversal avoids all three, because of the door edge). Their
weight is 3·11 + 11 = 44, so their value is 44 − 9·4 = 8.

**REPLACE here.** Remove B − D, keep the door edge, and add a gadget G on D plus P new points. If
- G has the same profile with some base b (b new points with two or three doors in T, b + 1 with one),
- 3P + e(G) − 9b ≤ 8, and P ≤ 10,
- L′ = (L − (B − D)) + G is in Q,

then L′ has the same forced points, s(L′) ≤ s(L) and fewer points, against the minimality of L (CASEB §9.4).

**Necessary local conditions.** Each holds for every choice of the rest of L:
- every G-edge has at most one door (linearity against the door edge);
- G plus the door edge is F₇-free and Q8-free;
- e_G[S] ≤ |S − D| for every S. If S contains all three doors, the door edge gives e_{L′}[S] ≥ e_G[S] + 1, so this
  is sparsity of L′ on S. If S misses a door, it follows from sparsity of G itself.

Write G = F (door-free edges) + M_k (pairs that make an edge with door k). The profile reads τ(F) = b,
τ(F + M_k) = b and τ(F + M_j + M_k) = b + 1, so each M_k is nonempty and e(G) ≥ |F| + 3 ≥ b + 3. In particular b ≥ 1: b = 0 would force F and every
M_k to be empty. A smaller member
of Q satisfies A′ (L is a smallest counterexample), so F does: 9b ≤ 3p_F + e_F ≤ 4P − 2.

**Theorem G10 (finite check).** No gadget with P ≤ 10 satisfies the profile, the value bound and the local
conditions. So REPLACE with a gadget that keeps the door edge and the exact profile cannot remove (S-b) at s = 5.

*Proof.*
- b ≥ 5: 45 ≤ 4P − 2 ≤ 38, impossible. b = 4 with P ≤ 9: 36 ≤ 34, impossible.
- b = 3, P = 10: the value bound gives e ≤ 5, but e ≥ 6.
- b = 1 forces P ≤ 4, and b = 2 forces P ≤ 7 (value bound with e ≥ b + 3). Also e ≤ P (sparsity on all points),
  so P ≥ b + 3. These cases, and b = 3 with 6 ≤ P ≤ 8, are covered by the exhaustive search below, run with the edge
  cap e ≤ min(8 + 9b − 3P, P). None gives a gadget (`results/conjb_sb_replace.log`). They were also run
  independently by CP-SAT with lazy F₇/Q8 cuts (`conjb_sb_gadget.py`, every new point used, one run per P; 20 runs,
  all INFEASIBLE, `results/conjb_sb_gadget.log`). The (8, 3) CP-SAT run finished close to its time limit and may
  return UNKNOWN on a slower machine, so the exhaustive run is the one G10 relies on.
- b = 3, P = 9 (e ≤ 8, so |F| ≤ 5) and b = 4, P = 10 (sparsity on all points gives e ≤ 10, so |F| ≤ 7; A′ on F
  gives p_F = 10 and |F| ≥ 6): exhaustive in `conjb_sb_replace.py`. It lists every F up to isomorphism (12 and 5
  classes), then every triple (M1, M2, M3) of sets of pairwise disjoint pairs. 769,246 and 10,120 triples are tested.
  At P = 9, 31 have the right profile and value, and all 31 fail sparsity on a set containing the three doors, by
  exactly one edge. At P = 10, none has the right profile and value. ∎

Cross-check: with the edge cap above, the exhaustive search has right-profile-and-value candidates in the small cases
only at (4, 1) and (7, 2), and they contain F₇. This matches the two CP-SAT runs that needed F₇/Q8 cuts. (With the
value bound alone as cap, (6, 2) and (8, 3) also have such candidates, 97 and 2,610 of them, and all fail the local
conditions.)

What G10 does not cover:
- gadgets that drop the door edge (then an edge may hold two doors, and the transversal with no door needs a cost);
- gadgets whose profile is larger than B's in some cell (this keeps s(L′) ≤ s(L) but may change the forced points);
- P = 11, which gives no smaller L′.
So (S-b) at s = 5 stays open, and it needs an argument that uses the rest of L, not a local exchange.

## G11. (S-b) at slack 5 is dead (proved; notes 757-36)

Setting: CONJB Part I under (K1), (K2). H⁺ = L + efx has a unique circuit C with point set S0, |S0| = c + 1, and
Z = H⁺[S0] has c edges. The doors d1, d2, d3 are the three points of circuit-degree 2. In (S-b) they form an edge
d1d2d3 of L, so each door lies in exactly one other edge e_i of Z, and e_i ≠ e_j (two doors in one more edge would
break linearity). By G9, the outside is one piece R, a block minus the tripod edge, with s(R) = 5 and three
one-door links. Notation as in CONJB: a(D) = 4c + 3 − 9τ_Z(D), where τ_Z(D) is the least transversal of Z
containing D, and a0 = a(∅) = s(Z).

**Step 1 (what (S-b) at s = 5 needs).** The exact formula (CONJB) gives s(H⁺) = max over D'' ⊆ D of
a(D'') + β(D''), where β(D'') = W(R) + 3 − 9·(least transversal of R meeting the pairs of the links whose door is not
in D''). R is in regime (I) with s(R) = 5, so β = s(R) + 3 = 8 if |D''| ≥ 2, and β = 8 − 9 = −1 if |D''| ≤ 1.
Since s(H⁺) = −2, D'' = ∅ gives a0 ≤ −1, and C0 (L ≠ Y here) gives a0 ≥ −1, so a0 = −1. Each pair D'' = {d_i, d_j}
gives a_ij ≤ −10, so τ_Z(d_i, d_j) ≥ τ(Z) + 1. This is σ(Z) = −3 in the language of CASEB §11.

**Step 2 (Y0).** Let Y0 = Z − d1d2d3 (an edge deletion, so Y0 keeps all c + 1 points) and t = τ(Z) − 1. Y0 is in Q: it is linear and F₇/Q8-free as part of H⁺, and
sparse because removing an edge of the unique circuit leaves H⁺ sparse. It has fewer points than L (R is not
empty), so (S1) applies to it and to its subgraphs. τ(Y0) is τ(Z) or t. If it were τ(Z), then
s(Y0) = s(Z) − 1 = −2, against (S1). So τ(Y0) = t and s(Y0) = 3(c + 1) + (c − 1) − 9t = a0 + 8 = 7.

**Step 3 (a pair of doors).** Fix i ≠ j and let W = Y0 − e_i − e_j, with the now isolated points d_i, d_j deleted.
W is in Q (a subgraph of Y0) and has c − 1 points and c − 3 edges: by Lemma CI only the doors have
circuit-degree 2, so every other point of e_i or e_j keeps an edge in W. (Deleting further isolated points would
only lower s(W).)
- If τ(W) ≤ t − 1, take a transversal X of W of that size. Then X + d_i + d_j meets every edge of Z: d_i meets the
  door edge and e_i, d_j meets e_j, and X meets the rest. So τ_Z(d_i, d_j) ≤ t + 1 = τ(Z), against Step 1.
- So τ(W) = t, and s(W) = 3(c − 1) + (c − 3) − 9t = s(Y0) − 8 = −1, against (S1).

Either way there is a contradiction. ∎

Steps 2 and 3 use only (S1) in its weakest form, slack ≥ 0 for members of Q with fewer points than H. They do
not use T\*, F3 or the forcedness of the doors.

**Theorem G11.** The collinear-door stars (S-b) do not occur at any piece slack. G9 killed s(R) = 4, and this section
kills s(R) = 5. With G8, this leaves (S-a) as the only star case in the sparsity blocker.

Remarks.
- Only one pair of doors is used, and forcedness of the doors is not used. The general form is this: if a0 = −1
  (with Z, Y0 as above and the doors pairwise joined by the edge d1d2d3), then a_ij = a0 for every pair. The 9-point
  circuit in `results/conjb_sb.log` has a0 = −1 and a_ij = −1, as it must.
- G10 showed that a local exchange cannot do this. The argument here instead uses the hull side Z, a part of the web
  outside the block.

## G12. (S-a) is dead: two doors that do not share the door edge (proved; notes 757-37)

Same setting as G11 (CONJB Part I under (K1), (K2)), but now the doors need not form an edge. Each door d_i lies in
exactly two edges of Z.

**Lemma D2.** If d1d2d3 is not an edge of Z, then a_ij ≥ −8 for some pair i < j.

*Proof.* For a pair i, j let W_ij = Z − d_i − d_j (delete the two points and their edges). W_ij is in Q, because
deleting edges of the unique circuit leaves H⁺ sparse, and it has fewer points than H, so (S1) applies to it. A
transversal X of W_ij plus d_i, d_j meets every edge of Z, so τ_Z(d_i, d_j) ≤ τ(W_ij) + 2.
- If d_i and d_j lie in no common edge, W_ij has c − 1 points and c − 4 edges, so
  a_ij = 4c + 3 − 9τ_Z(d_i, d_j) ≥ 4c + 3 − 9τ(W_ij) − 18 = s(W_ij) − 8 ≥ −8.
- If every pair of doors lies in a common edge, these three edges are distinct (the doors are not collinear), and
  each door lies in exactly two of them. So for a pair i, j, both edges at the third door d_k are deleted in W_ij,
  and d_k is an isolated point of W_ij. W_ij has c − 1 points and c − 3 edges, so a_ij ≥ s(W_ij) − 9. An isolated
  point is a non-block component, so (S1) gives s(W_ij) ≥ 1 and a_ij ≥ −8. (Deleting the isolated door too and
  using slack ≥ 0 gives a_ij ≥ −6.) ∎

**Theorem G12.** The star family (S-a) does not occur. More generally, if the three doors carry one-door links of a
single outside piece R in regime (I), and they are not collinear, then s(R) ≤ 3.

*Proof.* In regime (I), β(D'') = s(R) + 3 when |D''| ≥ 2, as in G11 Step 1 (at most one pair has to be met, and
each pair meets a minimum transversal of R). By the exact formula, −2 = s(H⁺) ≥ a_ij + s(R) + 3 for every pair, and
Lemma D2 gives s(R) ≤ 3. (S-a) has s(R) = 4 (R = G0, CASEB §10.2). ∎

Remarks.
- This also gives regime (I) with non-collinear doors directly from CASEB §8.3 (3 ≤ s(R) ≤ 5) and §10.2 (s = 3 is
  impossible), without the gadget work of G6–G8.
- Data: `gad_d2_check.py` (`results/gad_d2_check_11.log`) builds 5,740 circuits with three doors up to 11 points
  (Y + g with Y from the class list). No non-adjacent pair has a_ij < −8, and every non-collinear circuit has a pair
  with a_ij ≥ −8. Twelve non-collinear circuits have a pair at −10. In all twelve, W_ij is a copy of F₇, so it is
  not in Q and these circuits lie outside the setting. In the setting every adjacent pair has a_ij ≥ −9 (the count
  above with c − 3 edges). Whether every pair has a_ij ≥ −8 is open.
- With collinear doors the pair bound is only a_ij ≥ −9 (W_ij loses the door edge too, and the third door keeps
  its other edge). That is why (S-b) needed the extra step through Y0 in G11.

## G13. The tight family (B3′) is dead (proved; notes 757-38; idea credit: the idea seat checked the profile and gave the count in this form)

Setting: CASEB §5. L = Y + {d1, d2, y} + {d3, y, p}, where Y = L[S0], so the outside is one piece R = {y, p} (two
points, no edges, s(R) = 6) with a two-door link {d1, d2, y} and a one-door link {d3, y, p}.

**Step 1.** The two-door link is covered when d1 or d2 is in D'', and the one-door link when d3 is. Both are covered
for D'' = {d1, d3}, and then R costs nothing extra, so the exact formula (CONJB) gives
−2 = s(H⁺) ≥ a_13 + W(R) + 2 − 9τ(R) = a_13 + s(R) + 2 = a_13 + 8. So a_13 ≤ −10.

**Step 2 (the pair count of G12).** Z = H⁺[S0] has c + 1 points and c edges (Lemma CI), and the doors have
circuit-degree 2 under (K1), (K2). Let k be the number of Z-edges meeting {d1, d3}; since the two doors share at most
one edge, k ≥ 3. Let W = Z − d1 − d3, with c − 1 points and c − k edges. As in Lemma D2, W is in Q (it is linear and F₇/Q8-free as a
subgraph of H⁺ under (K1), and deleting circuit edges leaves H⁺ sparse) and has fewer points than L, and τ_Z(d1, d3) ≤ τ(W) + 2. So
a_13 = 4c + 3 − 9τ_Z(d1, d3) ≥ 4c + 3 − 9τ(W) − 18 = s(W) + k − 12 ≥ −9, by (S1). This contradicts Step 1. ∎

**Theorem G13.** (B3′) does not occur. Of the tight families of Theorem I, only (A) (L = Y, no outside) is left.

Remarks.
- The idea seat checked β = 8 for D'' = {d1, d3} by a direct count: W(H⁺) = (4c + 3) + 6 + 2, and a transversal of Z
  through d1 and d3 meets both links.
- The same argument with D'' = {d2, d3} also works. Only (S1) is used, not F3.

## G14. (B1) is dead (finite accounting check; notes 757-40)

Setting: CONJB Part I under (K1), (K2), case (B1) of Theorem I: one outside piece R with three one-door
links. The exact formula reads a(D) + s(R) + 3 − 9c(Ū) ≤ −2 for every door set D, where Ū is the set of links whose
door is not in D. G8–G13 used the hull side one pair at a time. Here all the hull and piece constraints go into one
finite check (`gad_b1_acct.py`, plain Python enumeration, `results/gad_b1_acct.log`):
- **Hull.** a(∅) ≥ −1 (C0). a(d) ≥ −3 (C1, for c ≠ 14; see below for c = 14). a(D + d) is a(D) or a(D) − 9. Every pair has a_ij ≥ −9
  (the G12/G13 count, with k ≥ 3). Non-collinear doors: some pair has a_ij ≥ −8 (Lemma D2). Collinear doors:
  a(∅) = max a(d), and a(∅) = −1 forces every a_ij = −1 (G11).
- **Piece.** (c); (V) with the 3 / 6 / 7 forced-point bounds; (FP); and, for collinear doors, the tripod on all
  three links, with no exempt triple. The tripod graph is in Q for every shape of the three link pairs: it is
  linear and Q8-free as in T2, and sparse by T2's count with CASEB Lemma SP. For F₇-freeness, a copy of F₇ through
  some z_i uses all four new edges. With N ≥ 5 pair points that needs at least 8 points (T2). For the star, G9(c)
  applies: the exempt edge x1x2x3 would make F₇ with the door edge. For the path {a,b}, {b,c}, {c,d}, the new edges
  give a and d degree 1, so the fifth edge is {a,b,d} or {a,c,d}, which contains a link pair, against linearity of L.
  For the triangle {a,b}, {b,c}, {a,c}, the fifth edge needs two of a, b, c, again a link pair.
  (V) uses one new rule for forced points:

  **Lemma OUT.** Let V be a set of links and k ∉ V. If min over Z ⊆ V of |Z| + c((V − Z) + k) > c(V), then both
  points of P_k are forced in R_V.
  *Proof.* A minimum transversal T of R_V has τ(R) + c(V) points. Let Z be its leaves. T ∩ V(R) covers R and meets
  the pairs of V − Z, and also P_k if T contains a point of P_k. Then |T| ≥ τ(R) + |Z| + c((V − Z) + k) > τ(R) + c(V). ∎

  (P) is the case V = ∅. Distinct links have distinct pairs (linearity), and two pairs share at most one point, so
  two forced pairs give at least three distinct points. The thresholds stop at 3, so counting 2 per pair is safe.

**Theorem G14.** No profile survives, for collinear or non-collinear doors. So case (B1) of Theorem I does not occur
when c ≠ 14. This covers all regimes II–IV beyond 12 points, and it gives regime (I) again.

**c = 14.** C1 then only gives a(d) ≥ −4, with −4 only when Z − d is a 14-point block. Rerun with that bound
(`gad_b1_acct.py c14`, `results/gad_b1_acct_c14.log`), one non-collinear profile survives: s(R) = 8, all pairs
forced, a(d) = −4 at every door. So Z − d is a block for every door d. Then Z is a block plus one point with two
disjoint edges into it. `gad_b1_c14.py` (`results/gad_b1_c14.log`) tries every such Z over the ten blocks: 50 of the
10,962 candidates are circuits with three doors of degree 2 and all other points of degree 3, and in none of them is
Z − d′ a block at every door. So (B1) is dead at c = 14 too.

Remarks.
- Control: if the target −2 is relaxed to −1, then 4 + 3 profiles survive (18 + 19 at 0). So the check has no slack.
- Without Lemma OUT, the only non-collinear survivor has s(R) = 7 and all three pairs forced, with a = (6; −3, −3, −3;
  −3, −3, −3; −12). Lemma OUT kills it through R_{ij}: the leaves of i and j and the pair of the third link give at
  least 4 forced points, but s(R_{ij}) = 7 + 8 − 9 = 6.
- With collinear doors, the profiles that survive without the tripod are s = 4 (the star of G9) and s = 13 with
  every pair forced. The tripod kills both.
- Lemma OUT changes nothing in the F₇/Q8 door accounting (the 13 + 1 one-door survivors stay).

## What is left for GAD

1. Nothing for regime (I) in the hull setting: it is the star only (G8).
2. The star pieces in the sparsity blocker: (S-a) is untouched. (S-b) is reduced by G9 to s(R) = 5 with R a block
   minus a tripod, which means L contains a block attached to the rest only at the doors. G10: no replacement
   gadget with at most 10 new points does the job. G11 kills it with the hull side, so (S-b) is dead. G12 kills
   (S-a) with a pair-of-doors count. No star case is left.
3. Outside GAD proper: the same pair count kills the tight family (B3′) (G13).
4. Case (B1) of Theorem I is dead (G14, including c = 14), so the (B1) regimes II–IV need no more data.

## Files

- `gad_s4_blocks.py`, `results/gad_s4_blocks.log`: the finite check in G3.
- `gad_relax.py`, `results/gad_relax_8.log`: the relaxation table in G5.
- `gad_f7_gadgets.py`, `results/gad_f7_gadgets_8.log`, `results/gad_f7_gadgets_9.log`: blocker data for G7.
- `gad_tripod_blocks.py`, `results/gad_tripod_blocks.log`: the finite check in G8.
- `conjb_sb_gadget.py`, `results/conjb_sb_gadget.log`, `conjb_sb_replace.py`, `results/conjb_sb_replace.log`: the
  finite checks in G10.
- `gad_d2_check.py`, `results/gad_d2_check_11.log`: data for Lemma D2 (G12).
- `gad_b1_acct.py`, `results/gad_b1_acct.log`, `results/gad_b1_acct_c14.log`, `gad_b1_c14.py`,
  `results/gad_b1_c14.log`: the finite checks in G14.

## G5. Which class conditions the gadget bounds use (data, `gad_relax.py`)

Least slack of regime-(I) gadgets on at most 8 points, with conditions dropped (m ≤ n − 2 and linearity always kept):

| shape | full (SP, F7, Q8) | plain sparsity, F7/Q8-free | SP, F7 and Q8 allowed | linear only |
|---|---|---|---|---|
| N = 6 | 7 | 4 (Pasch) | 7 | 4 (Pasch) |
| N = 5 | 6 | 6 | 6 | 6 (also at 9 points) |

- For N = 6, only SP matters at this size. The Pasch configuration has slack 4 and dies by SP (CASEB §9.2).
- For N = 5, nothing beyond linearity matters up to 9 points. This is a small-size artefact, not a lead: adding k
  disjoint copies of F₇ (slack −1 each, m = n − 2 kept overall) to the 7-point gadget gives linear examples of slack
  6 − k. So any proof of GAD for N = 5 must use membership in Q (through T\* or F3 on smaller members), just as G2–G4 do.

Logs: `results/gad_relax_8.log`.
