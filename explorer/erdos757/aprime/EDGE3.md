# Notes 757-24: Lemma EDGE3 (an edge of three degree-2 points) and atom data

Status: Lemma EDGE3 (1)–(3) is a hand proof (internal idea seat, on-call answer 31). The corollary is
CONDITIONAL on GAD (CASEB.md §10.4), which is checked by data only for pieces up to 12 points. The data sections are
computer checks. Nothing here closes a case: see "What this does and does not give".

Standing setting (as in JOBA.md): H is a smallest T* counterexample, least in (n, m), so H is leafless, s(H) ≤ 0, and
Lemma EC holds (every edge is critical).

## Setting

g = xyz an edge with d(x) = d(y) = d(z) = 2. Other edges {x} ∪ P_x, {y} ∪ P_y,
{z} ∪ P_z. B = H − {x,y,z} (in Q, smaller). Two of the pairs may share one point,
never two (linearity). β_j = least number of extra points, over τ(B), for a
transversal of B meeting at least j of the three pairs (β_0 = 0 ≤ β_1 ≤ β_2 ≤ β_3).

## Lemma EDGE3

(1) τ(H) = τ(B) + 1 + t with t = min(β_2, 1 + β_1, 2), and s(H) = s(B) + 4 − 9t.
    So t is 1 or 2.
(2) If t = 1: s(B) = 5 + s(H) ≤ 5; β_1 = 0 for each single pair (each pair is met by
    some minimum transversal of B); no minimum transversal of B meets two of the
    pairs; β_3 = 1; a point lying in two pairs is forced in B.
    That is: B with P_x, P_y, P_z is exactly a regime-(I) piece of CASEB.md §8.3.
(3) If t = 2: s(B) = 14 + s(H); all three pairs are forced pairs of B; β_2 = 2;
    and s(B) ≥ 11.

Proof. (1) The four edges at x, y, z: a transversal of B meeting j pairs needs
1 more point if j ≥ 2 (the point of g on the unmet edge, or any point of g),
2 if j = 1, and 3 if j = 0. W(H) = W(B) + 9 + 4. Since
s(B) ≥ 0 ≥ s(H), t ≥ 1.
(2) s(B) ≤ 5 excludes a forced pair (cost 6, Lemma 9; the two points of a pair
share an edge of H, so none of B), so β_1 = 0 for each pair. t = 1 gives β_2 ≥ 1.
By Lemma EC, τ(H − g) = τ(H) − 1 = τ(B) + 1. H − g is B plus three pendant edges, and
its transversal number is τ(B) + min(β_3, 1 + β_2, 2 + β_1, 3) = τ(B) + min(β_3, 2).
So β_3 = 1. A point w in two pairs that lies in a minimum transversal would meet
two pairs.
(3) t = 2 needs β_2 = 2 and β_1 ≥ 1, i.e. every pair forced. Put B_x = H[B ∪ {x}]
(B plus a pendant edge on P_x): τ rises by 1, s(B_x) = s(B) − 5, and P_y ∪ P_z stays
forced in B_x because β_2 = 2. At least three forced points: s(B_x) ≥ 6 (Theorem 10
and the component count). ∎

## Corollary (conditional on GAD)

GAD (CASEB.md §10.4; data: true for pieces up to 12 points, connected or not): a
regime-(I) piece is a star with slack ≥ 4. Then in case t = 1:
- the three other edges at x, y, z pass through one point y0: with g they form a T7
  (pencil at y0, transversal g);
- y0 is forced in B, so s(B) ≥ 3 + d_B(y0) + nb(B − y0), i.e.
  d_H(y0) ≤ 5 + s(H) − nb(B − y0);
- s(H) ≥ −1;
- the outer points a, b, c (P_x = {y0, a}, ...) each lie in a minimum transversal
  of B but no two of them together.
H then has the profile of the F7 configuration with the line abc replaced by B:
s(H) = s(B) − s(G0) + s(F7) = s(B) − 4 − 1. (REPLACE cannot be used to finish as in
CASEB §9.3, because the replaced graph is F7 itself, which is not in Q.)

## Data

- `joba_edge3.py` (log `results/joba_edge3.log`): in the 9 blocks, every one of the 12 all-degree-2 edges has
  β_1 = 0 for each pair, β_2 = 1, β_3 = 1, and formula (1) holds. (Blocks have s = 0, so they are not counterexamples;
  this only checks that the bookkeeping in (1)–(2) is right on the extremal objects.)
- `joba_f123.py` (log `results/joba_f123.log`), checks F1–F3. Here t′ = τ(H) − τ(B) = t + 1.
  - Blocks: all 12 all-degree-2 edges are stars (the three pairs share a point y0), with s(B) = 5, t = 1, y0 forced in
    B, d_H(y0) = 4 (11 times) or 3 (once). The outer points are co-edged in 1, 2 or 3 pairs (5, 6 and 1 edges), with
    degrees (2,3,3) ×10 or (3,3,3) ×2. 2 of the 9 blocks have no all-degree-2 edge.
  - Slack-1 atoms (no 1- or 2-edge cut; 10 and 12 points): at t = 1, s(B) = 6 (one level above regime (I), so no
    conflict with the lemma, which needs s(H) ≤ 0): 50 stars and 102 non-stars. 8 cases have t = 2 with s(B) = 15.
    55 of the 180 twelve-point atoms have no all-degree-2 edge; both 10-point atoms have one.
- `joba_cuts3.py` (log `results/joba_cuts3.log`), E1/E2: all bipartitions with exactly 3 crossing edges of the atoms of
  slack ≤ 2, recording side sizes, side slacks, t = τ(H) − τ(A) − τ(B) and the split pattern. In blocks the dominant
  3-cut is a single all-degree-2 edge against the rest (the case of Lemma EDGE3).
- `joba_cuts3b.py` (log `results/joba_cuts3b.log`), per class: of the 3,815 slack-2 atoms at 17 points, 3,342 have a
  3-cut with a side that is a slack ≤ 1 member on 10 or 12 points, 451 have 3-cuts but no such side, and 22 have
  least cut > 3.

## What this does and does not give

It turns GAD (item 2 of the open list) into a statement about job (a). It does not
close anything: the configuration is not universal (2 blocks lack it), the star
case is alive (the blocks have it), and t = 2 is alive (11 ≤ s(B) ≤ 14).

## Where job (a) stands (assessment)

Proved: a smallest T* counterexample is an atom (no leaf under F3-type leftovers,
no cut vertex, no 1- or 2-edge cut given F3). Open: "an atom above 14 points has
slack ≥ 1". The 3-cut level does not reduce further in the same way, because the
blocks themselves have 3-cuts, and sides of slack up to 8 occur. I do not see a
hand proof of the atom statement. The honest next options are (i) a potential-
function strengthening of T* that also prices slack-1 and slack-2 members (so the
induction has room), designed from the slack-1/2 atom data; (ii) extending the
exhaustive check (T* is verified to 28 points) and publishing the structure
theorem as it stands.
