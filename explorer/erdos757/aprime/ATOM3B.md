# The census assumption for 3-edge cuts: which statements it really uses (notes 757-58, data)

Status: §§1–3 are **data and bookkeeping, not a proof**; §4 is a hand argument and §5 a search over hand lemmas, both unaudited. §1 turns the "unseen profiles are impossible" assumption of
`ATOM3.md` §§2–7 into an explicit, finite list of side statements. §2 corrects a lookup error in `atom3_phi.py` that
made the census look stronger than it is: with the error fixed, a **second survivor shape** (24 profile pairs at
s(H) = 0) appears next to the STAR3 pencil. §3 records 16-point pieces that beat the 12-point census for one profile.

Setting and notation as in `ATOM3.md` §§1–2: H a smallest T* counterexample, an atom (given F3), with a 3-edge cut
V(H) = K ⊔ R. For a side X, its three crossing *parts* (a point or a pair each) have a sharing pattern, a cost vector
c over the 7 nonempty sets of parts (least extra cost over τ(X) of a transversal meeting those parts), and δ (least
|S| − e[S] over point sets S holding every crossing point of X). c is listed in the order
(1, 2, 3, 12, 13, 23, 123) of the parts.

## 1. The statements the census lookup uses

`atom3b_needs.py` (log `results/atom3b_needs.log`) reruns the survivors of `atom3_profiles.py` (9,934 profile pairs)
against the census of `atom3_census.py` (rebuilt: 7,283 classes, 7,950 profiles, as before), with the lookup closed
under reorderings of the parts (§2) and the disconnected gadget G0 counted. For each pair and each δ split that the
census kills, it records which side statements the kill uses, in the form

  **(pattern, c, δ ≥ d) ⇒ s(X) ≥ v**,

with v the least value that does the job, never above the least census slack of a dominating profile. A statement
counts as a gap only when v exceeds the proven local bound L (`side_lower`, `block_ok`). Statements implied by another
one with a weaker hypothesis (same pattern, c and d pointwise smaller, v at least as large) are removed.

**Result.**
- **68 statements** (341 before removing implied ones) in **15 shape families**.
- **They ask for little.** Each asks for a finite slack v (1 to 15). The gap v − L over the proven bound is 1 for 24
  statements, 2 for 34, 3 for 3 and 4 for 7. Only **6 of the 68** concern a profile that no census class realises; the
  other 62 ask for at most the least slack the census actually sees (32 of them for exactly that value, so those are
  sharp on small pieces).
- **No statement contains F3.** A statement implies a case of F3 only if its parts are three single points, its
  hypothesis is no stronger than "three forced points" (c ≤ 1 everywhere) and v ≥ 7. None of the 68 does.
- **Two kinds of statement.**
  - *Forced kind* (28 statements): every crossing part is forced in X (c = 1 on each part), and meeting several parts
    costs extra. They ask for more than F3 and Theorem 10 give (L = 6 to 13, v = 7 to 15). Example: three forced points,
    two of which cost 2 to meet together, need s ≥ 9 (proved: 7). Hardest: three disjoint forced pairs, any two costing 2
    together, need s ≥ 15 (proved: 11; the census has one at exactly 15). These have *stronger* hypotheses than F3
    (costs that add up) and look like "independent forced gadgets have additive slack".
  - *Co-optimality kind* (40 statements): the parts can each be met by a minimum transversal but not together. Example:
    three points pairwise in no common minimum transversal, with δ ≥ 3, need s ≥ 3 (proved: 1). These are of the
    PAIR-E / Lemma 11 kind.
- **Which families carry weight** (survivor pairs that come back when a family is assumed only at its proven bound):

| dropped | pairs revived (of 9,934) |
|---|---|
| nothing | 0 |
| all forced-kind statements | 3,074 |
| all statements with any forced part | 6,638 |
| everything (local bounds only) | 9,934 |
| one shape family at a time | 0 to 768 each; one family (a point plus two pairs through it) is not needed |

**Reading.**
- The route is not blocked by F3: nothing on the list is F3 or contains it. But every family except one is used, and
  about a third of the survivors rely on the forced kind.
- The forced kind has a common shape: several forced parts whose joint cost is additive. Deleting a forced point keeps
  τ and keeps additive costs, and a pendant edge on a forced pair raises τ by one and keeps additive costs, so iterating
  these gives most of the bound but loses the "+1 for a non-block" term at each step (idea seat, unaudited). What is
  missing is a statement of the kind "two non-adjacent leaves cost 2" (LEAF2) or "three pairwise non-adjacent forced
  leaves cost 9" (LEAF3f).

## 2. Correction: the census lookup missed every reordering of the parts

`atom3_census.py` lists each unordered triple of parts once, in one fixed order (single points before pairs, then in
label order), and each pair in vertex order, so a pair can carry the labels (1, 0). The survivors of `atom3_profiles.py` meet a side's parts in every order, because part i of K and part i
of R form the crossing edge h_i. `atom3_phi.py` looked profiles up in exactly that order, so it found nothing for a
reordered profile, or for a pair whose labels came out in the other order. In particular **no side with part sizes (2, 2, 1), (2, 1, 2), (2, 1, 1) or (1, 2, 1) was ever found**,
and in the "impossible" row of `ATOM3.md` §2 every mixed-size profile pair was dismissed because one of its sides
always has one of these size orders.

`perm_close` in `atom3_profiles.py` now closes the census under the six reorderings of the parts and
the two orders of the points in each pair (7,950 → 15,971 profile keys), and
`atom3_phi.py` and `atom3b_needs.py` use it by default (`noperm` gives the old lookup). Corrected table
(`results/atom3_phi_perm.log`; the old one is `results/atom3_phi.log`):

| assumption for unrealised profiles | old: survivors with s(H) ≤ 0 | corrected | corrected, G0 counted |
|---|---|---|---|
| none (slack ≥ 0 only) | 9,934 | 9,934 | 9,934 |
| slack ≥ 8 | 474 | 906 | 906 |
| impossible | 160 | **184** (160 STAR3 + 24 new) | 184 (160 at −1, 24 at 0) |

**The new survivor shape (24 pairs, all one shape up to symmetry and up to which label the shared point carries), at s(H) = 0, t = 2.**
- K meets the cut in two single points k1, k2 and a pair {k3, k4}. All four points are forced in K, any one or two parts
  cost 1 to meet, all three cost 2: c_K = (1, 1, 1, 1, 1, 1, 2). s(K) = 7, the census minimum (9 points).
- R meets the cut in pairs {r0, r1}, {r0, r2} and a point r3. All four are forced in R, c_R = (1, 1, 1, 1, 1, 1, 2),
  δ_R ≥ 3. s(R) = 8, the census minimum (5 points; the proven local bound is 7, so "s(R) ≥ 8" is one of the §1
  statements).
- The crossing edges are {k1, r0, r1}, {k2, r0, r2}, {k3, k4, r3}; r0 lies on two of them.
- The smallest R is the *bowtie* R0: a point x with edges {x, r0, r3} and {x, r1, r2} (τ = 1, the only minimum
  transversal is {x}). Gluing the smallest K and R gives 14 points at slack 0, so this is again block-shaped gluing,
  like the STAR3 pencil.
- §4 (Lemma BOW) reduces this shape to EDGE3.

**What stays true.** STAR3, STAR3+ and BLOW (`ATOM3.md` §§5–7) are hand arguments about the pencil shape and do not
use the census; they are unaffected. What changes is the claim around them: under the strongest census assumption a
3-edge cut in a smallest T* atom leaves EDGE3 and the bowtie shape above. §4 then reduces the bowtie shape to EDGE3,
so (if §4 passes audit) the conclusion "only EDGE3 is left" holds again, now with the corrected lookup.

## 3. Pieces beyond 12 points can beat the census: a block plus two pendant edges

Take a block B, a point a of B and two pairs P1, P2 of B, neither inside an edge, such that **no minimum transversal of
B contains a and meets both pairs**. Add new points b, c and edges b + P1, c + P2. The result X has 16 points, 14 edges,
τ = 6 and slack 8, and a, b, c are forced with c = (1, 1, 1, 1, 1, 2, 2) on the parts (a), (b), (c), δ = 2. Such
(a, P1, P2) exist: 24 choices in Q over the ten 14-point sets (4 each in S2, S3, S5, S6, S8, S9; none in S1, S4, S7;
`atom3b_blockpend.py`). The 12-point census had slack 10 as the least for this profile.

So the least slack for this profile drops from 10 (12-point census) to 8 once 16-point pieces are allowed. With the
lookup of §2 no statement of §1 asks for this profile (the nearest one, line "(1, 1, 1, 1, 2, 2, 2) ⇒ s ≥ 9", needs two
costly pairs and is not dominated by X), and adding all 3-part profiles of the 24 pieces to the census changes no
survivor and no statement (`results/atom3b_blockpend.log`). Under the old lookup the list did contain
"(1, 1, 1, 1, 1, 2, 2), δ ≥ 2 ⇒ s ≥ 9", which these pieces refute.

The lesson is the one the census assumption is about: blocks with small attachments sit above 12 points and have lower
slack for some profiles than anything in the census. These pieces are exactly the exceptional case (i) of the deletion
argument for the forced kind (idea seat): b and c non-adjacent leaves with X − b − c a block, and the finite block check
does not rule it out. Any proof of the forced-kind statements has to handle "block plus pendant edges" explicitly.

## 4. The bowtie shape reduces to EDGE3 (Lemma BOW, hand argument)

Status: hand argument, **unaudited**. Uses T* below n, FD (`CASEB.md` §1), Fact P, F3, Theorem 10 and Lemma 8 (step 2), the atom's lack of leaves, and a
finite check on the blocks (`atom3b_bowtie.py`, `results/atom3b_bowtie.log`). The reduction for R = R0 is due to the
idea seat.

**Setting.** H is a smallest T* counterexample, an atom, with a 3-edge cut K ⊔ R of the bowtie shape of §2: crossing
edges h1 = {k1, r0, r1}, h2 = {k2, r0, r2}, h3 = {k3, k4, r3}; k1, …, k4 forced in K with
c_K = (1, 1, 1, 1, 1, 1, 2); r0, …, r3 forced in R with c_R = (1, 1, 1, 1, 1, 1, 2) on the parts {r0, r1}, {r0, r2},
{r3}. So t = 2 and s(H) = s(K) + s(R) − 15.

**Lemma BOW.** In this setting s(R) ≥ 8, s(K) = 7, s(R) = 8 and s(H) = 0, and H contains the EDGE3 configuration (an
edge of three degree-2 points whose three other edges form a pencil). More precisely, either R is the bowtie R0, or H
is the block S1 with its bowtie at the point 212 blown up into R.

*Proof.*
1. **s(R) ≥ 8.** In H every point has degree ≥ 2 (no leaf), and r3 lies on one crossing edge, so d_R(r3) ≥ 1.
   - r3 is forced, so FD gives s(R) ≥ 3 + d_R(r3) + s(R − r3), with τ(R − r3) = τ(R).
   - r0 is forced in R − r3: a minimum transversal T′ of R − r3 through r0 gives the transversal T′ + r3 of R, of size
     τ(R) + 1, meeting all three parts. That contradicts c_R(all) = 2. So FD again gives
     s(R − r3) ≥ 3 + d′(r0) + s(R − r3 − r0), with d′ the degree in R − r3, and T* below n gives
     s(R − r3 − r0) ≥ nb(R − r3 − r0).
   - Together s(R) ≥ 6 + d_R(r3) + d′(r0) + nb(R − r3 − r0). If s(R) ≤ 7, then d_R(r3) = 1, d′(r0) = 0 and
     R − r3 − r0 is a union of blocks (no isolated points, which are non-block components). d′(r0) = 0 means every edge
     of R at r0 contains r3, so by linearity r0 has at most the one edge of r3.
   - Let {r3, u, w} be r3's edge (possibly u = r0). r1 lies in R − r3 − r0, so in a block. By Fact P (two points of one
     block, or one point in each of two blocks) there are minimum transversals of the blocks whose union contains r1 and
     a point of {u, w} other than r0. (u = r1 or w = r1 is impossible when u = r0: then h1 ⊇ {r0, r1} would share two
     points with r3's edge. Otherwise it only helps.) The union covers R − r3 − r0 and r3's edge, hence all of R, and has
     τ(R − r3 − r0) ≤ τ(R) points. So it is a minimum transversal of R through r1, against r1 being forced.
   - Hence s(R) ≥ 8.
2. **Side slacks.** K has at least three forced points, so s(K) ≥ 7 (F3 and Theorem 10 for a connected K; Lemma 8's
   spread bounds otherwise; this is `side_lower`). s(H) ≤ 0 gives s(K) + s(R) ≤ 15, so s(K) = 7, s(R) = 8, s(H) = 0.
3. **R has at least 5 points, with equality only for R0.** R contains the four forced points and τ(R) ≥ 1 (else every
   point is isolated and s(R) = 3|R| ≠ 8). On 5 points, s = 15 + m − 9τ = 8 forces τ = 1, m = 2; the fifth point x then
   lies on both edges, which split r0, …, r3 into two pairs. Neither {r0, r1} nor {r0, r2} lies in an edge of R (each
   lies in a crossing edge), so the edges are {x, r0, r3} and {x, r1, r2}: R = R0. Four or fewer points cannot give
   slack 8 (4 points carry at most 1 edge).
4. **R = R0 gives EDGE3** (idea seat). In H, x, r1 and r2 have degree 2 (x on the two bowtie edges, r_i on the bowtie
   edge and h_i), so g = {x, r1, r2} is an edge of three degree-2 points. Their other edges {x, r0, r3},
   {r1, r0, k1}, {r2, r0, k2} all pass through r0, a pencil at r0. This is the EDGE3 star configuration, and r0 has no
   further edge, so in B = H − {x, r1, r2} the hub r0 is isolated (`ATOM3.md` §9(b), hub degree 0).
5. **R ≠ R0: swap R → R0.** Put H′ = K + R0 + the same crossing edges.
   - c_{R0} = (1, 1, 1, 1, 1, 1, 2) = c_R, so t is unchanged and s(H′) = s(K) + 8 − 15 = 0. By step 3, H′ has fewer
     points than H.
   - *H′ is in Q.* Linearity: each crossing edge meets R0 in its part, and no part lies in an edge of R0.
     Sparsity: for S = S_K ∪ U with U ⊆ R0 and j crossing edges inside S, the condition is
     (|S_K| − e[S_K]) + (|U| − e[U]) − j ≥ 2, and only j ≥ 1 needs checking. Each crossing edge has a pair on one side
     and a point on the other, and a side's term is ≥ 2 when it holds a pair (sparsity of K; for R0 by inspection), ≥ 1
     otherwise; this settles j = 1. A U holding the R0-points of two or three crossing edges contains {r0, r1, r2},
     {r0, r1, r3} or {r0, r2, r3}, and every such U ⊆ R0 has |U| − e[U] ≥ 3; with |S_K| − e[S_K] ≥ 2 this settles j = 2, 3.
     F₇ and Q8: both have minimum degree 2. A copy through r1 uses both its edges, so contains x; likewise for r2 and r3
     (r3's edges are {x, r0, r3} and h3); a copy through r0 uses two of {x, r0, r3}, h1, h2, so contains x, r1 or r2,
     hence x. So a copy meeting R0 contains x and both its edges, hence r0, …, r3, and then (r1, r2, r3 having degree 2)
     h1, h2, h3: at least 9 points, more than F₇ (7) or Q8 (8) has. So every copy lies in K, and K ∈ Q.
   - By minimality, H′ (connected, since every component of K holds a crossing point) has slack ≥ 1 unless it is a
     block. So H′ is a 14-point block and |K| = 9.
6. **The block.** H′ is a block containing a bowtie {x, r0, r3}, {x, r1, r2} with x, r1, r2, r3 of degree 2, r0 of
   degree 3 and r0's other edges through r1 and r2. Over the ten 14-point sets (`atom3b_bowtie.py`), the only such
   bowtie is in S1, at x = 212, r0 = 0, {r1, r2} = {195, 229}, r3 = 106 (the remnant K has 9 points, 7 edges, τ = 3,
   slack 7 and the right profile c_K). So H is S1 with this bowtie blown up into R, |R| = n − 9 ≥ 20.
7. **A second EDGE3 edge.** S1's edge {408, 454, 500} avoids the bowtie, has three degree-2 points, and its three other
   edges meet at 526, also outside the bowtie. All these edges lie in K or are crossing edges, so they are edges of H
   and the points keep their degrees. So H contains this EDGE3 configuration (as in STAR3+, `ATOM3.md` §6). ∎

**Reading.** Together with §2, every 3-edge cut in a smallest T* atom, under the census assumption (unseen profiles
impossible, lookup corrected), produces an EDGE3 configuration. The census assumption itself (§1) and EDGE3 remain
open.

## 5. Forced kind: what the deletion and pendant lemmas already prove (757-58, bookkeeping over hand lemmas)

Status: bookkeeping, **unaudited**. Each step is an existing lemma; the script only searches for chains of them.

`atom3b_engine.py` (log `results/atom3b_engine.log`) takes a side profile (parts, lower bounds c on the costs) and
looks for a chain of the following steps, each sound for a side X of a smallest T* counterexample (X has at most n − 3
points, since the other side holds an edge; every intermediate web stays below n − 1 points, so T* up to n(Y) + 1 is
available for Lemmas 9 and 14):
- **DEL(S)** (FD |S| times; idea seat's rule). If c(S) ≥ |S| and D holds one point of each part of S, all distinct,
  then a transversal containing D costs exactly τ + |D|, so τ(X − D) = τ(X) and s(X) = s(X − D) + 3|D| + e(D), with e(D)
  the number of edges at D. In X − D a set T of the other parts costs at least c(S ∪ T) − |S| (a transversal of X − D
  plus D is one of X). At the start e(D) ≥ ⌈|D|/3⌉ (each crossing point on one crossing edge has degree ≥ 1 in X,
  because H has no leaf); later e(D) ≥ 0.
- **PEND(P)** (Lemma 9's construction). P a pair part with c(P) ≥ 1, so both points are forced; they share no edge
  (they lie in a crossing edge). X + {z} ∪ P is in Q, has τ + 1, slack s − 5 and a leaf z, and a set T of the other
  parts costs at least min(c(T), c(T ∪ P) − 1) there.
- **PEND2** (Lemmas 9 and 14). Two forced single parts: co-edged gives s ≥ 7 (Lemma 14); otherwise the pendant edge
  pqz as in PEND, with the part "p or q".
- **Gadget swaps STAR and TRI** (idea seat; top level only, new since the first audit). Replace the other side by a
  small gadget G glued by the same three crossing edges. STAR (three distinct single points a_i, δ ≥ 3 so a1a2a3 is
  not an edge): new points y, k1, k2, k3, edges k1k2k3 and {k_i, y, a_i} (GAD §G8's R⁺⁺). TRI (three disjoint pairs,
  δ ≥ 3): new points k1, k2, k3, edges k1k2k3 and {k_i} ∪ P_i. In both, X + G is linear, sparse (this is where δ ≥ 3
  is used), and F₇- and Q8-free. F₇: a copy through a gadget point contains the whole gadget, so for STAR it is the
  pencil plus k1k2k3 plus the line a1a2a3 (excluded by δ ≥ 3), and for TRI it needs 9 points. Q8: every Q8 edge holds a
  twin of degree 3, and the edge k1k2k3 has none (k1, k2, k3 have degree 2), so no copy uses the gadget (audit wording). τ rises by Δ = min over sets J of parts met of c(J) + (cost of the rest of G), so
  T* on X + G gives s(X) ≥ 9Δ − w(G) + 1, with w = 16 (STAR) or 13 (TRI). The +1 needs X + G not to be a 14-point block. A direct
  check over the ten 14-point sets (Auditor): the only STAR gadget in a block is in S1 (y = 0, g = {195, 212, 229}),
  whose 10-point remnant has δ = 2, so it fails δ ≥ 3; no block contains a TRI gadget. (The engine's census test for
  this is weaker, since the census has connected classes only.) Valid when the
  other side has more than 4 (STAR) or 3 (TRI) points; otherwise the other side is the gadget and H is the EDGE3 star
  or tripod configuration itself.
- **End bounds.** s ≥ 1 with a leaf (T*); forced points 1 → 3, 2 → 6 (Lemmas 9, 14), ≥ 3 → 7 (Theorem 10 and F3, with
  Lemma 8 for several components); representative deletion 9c(S) − 6|A| + e(A).

**Result.** Of the 28 forced-kind statements of §1, **15 follow** from DEL, PEND and PEND2. The gadget swaps add two
co-optimality statements, both conditional on the other side's size: three pairwise non-co-optimal points with δ ≥ 3
need s ≥ 3 (STAR), and three disjoint pairs, pairwise not met together, δ ≥ 3, need s ≥ 6 (TRI). So **17 of 68**. Two examples, checked by hand:
- Three forced points a, b, c with c(ab) = 1, c(ac) = c(bc) = 2: delete c first (it is additive with both others);
  a and b stay forced in X − c, so s(X) ≥ 3 + d(c) + 6 ≥ 10 (idea seat: "delete the additive part first").
- A forced point a and forced pairs P1, P2 with every two parts costing 2 and all three 3: delete a (+4), then the
  pairs cost 1, 1 and 2 together; a pendant on P1 (+5) leaves P2 forced (+6): s ≥ 15.

**Still open in the forced kind (13).**
- *Three disjoint forced pairs (or a point and two pairs) whose pairs cost 2 but all three only 2*: need 14 or 15,
  the chain gives 12. The idea seat's tripod gadget X + k1k2k3 + {k_i} ∪ P_i (τ + 3, slack s − 14) gives 15 whenever it
  is in Q and smaller than H; it fails sparsity exactly when the six pair points lie in one tight set of X (δ_X = 2), and
  X + gadget cannot be a block (it would make |X| = 11, and the census has no 11-point X of this profile below slack 15).
  Not yet written as a proof.
- *No additive part*: all one- and two-part costs 1, all three cost 2 (or one costly pair only), at δ ≥ 3 or 4, needing
  8 or 9 against 7 proved. Deletion of any part frees another. These are equality-type statements next to F3.
- *(point, point, their pair)*, all forced with all costs 1, δ ≥ 3: needs 7 against 6.

## 6. Disconnected sides (757-59, data)

Status: data, **unaudited**.

A side of a 3-edge cut may be disconnected; every component holds a crossing point, because H is connected. The census
lists connected classes only, and G0 (an isolated point plus an edge, `ATOM3.md` §5) was added by hand.
`atom3b_disc.py` (log `results/atom3b_disc.log`) builds every disconnected side from census components:
- an *item* of a component is a part inside it, or one point of a pair part that is split between two components;
- a component's profile on 1, 2 or 3 items comes from the connected classes (all up to 11 points, 12 points up to
  slack 7, the ten 14-point sets, and the isolated point); 3 items use the main census closed as in §2;
- slack and δ add over components, and the cost of meeting a set of parts is the least, over the choice of a witness
  point for each split pair, of the sum of the component costs. Only Pareto-minimal component profiles are combined,
  which loses nothing for the dominance lookup.

It gives 2,106 disconnected side profiles and reproduces G0 (slack 4, δ 3). With them added (`extra=` option of
`atom3_phi.py` and `atom3b_needs.py`):
- **The "impossible" row is unchanged**: 184 survivors, the STAR3 pencil (160) and the bowtie (24). So disconnected
  sides from small components add no new survivor shape, and G0 was the only one that mattered there.
- The "slack ≥ 8" row grows from 906 to 1,302.
- The statement list becomes 69 (from 68). The slack each statement asks for is unchanged, but disconnected sides lower
  several census values to exactly the value asked for (for example three forced points with one cheap pair:
  census 10 → 9 = v). So more statements are now sharp. Two statements about unrealised profiles become realised, and some statements
  split into a δ ≥ 4 or 5 variant that no census class realises (8 unrealised in all, was 6).
  Dropping the forced kind revives 3,470 survivor pairs (was 3,074); the engine of §5 still closes 17.

**Limits.** Components come from the same census (up to 12 points), so a disconnected side with a large component is
covered only as far as the connected census is.

**Limits.** As in `ATOM3.md` §3: connected census classes only in §§1–5 (G0 added by hand; §6 adds disconnected sides), nothing above 12 points apart from
§3, and "dominates" compares c and δ only. A proof may split the work between the two sides of a pair differently
(pairs marked `opt` in the log can be killed from either side).

## 7. Three more rules, and swapping in any small web (757-61, bookkeeping over T*, Lemmas 8, 9, 14, F3; data)

Status: bookkeeping, **unaudited**. Input: the 69 statements of §6 (`results/atom3b_disc.log`).

**Two engine rules** (`atom3b_engine.py ... codel`, log `results/atom3b_engine_codel.log`):
- **CODEL** (delete a co-optimal point). If a part i has c(i) = 0, some minimum transversal contains a point p of it
  (for a pair part, the engine takes the worse of its two points). Then τ(X − p) = τ(X) − 1 and
  s(X) = s(X − p) − 6 + d(p), with d(p) ≥ 1 at the start for a point on one crossing edge (H has no leaf). In X − p a
  set T of the parts avoiding p costs c'(T) = c_X(T ∪ {p}) − 0 ≥ c(T ∪ {i}): a transversal of X − p plus p is one of X
  containing p, and back. Parts containing p are dropped (that loses nothing for soundness). Typical use: in X − p the
  other parts become forced, and Lemmas 9/14/F3 or a pendant apply there.
- **T\* plus blocks.** A side with slack ≤ 0 is a block or made of blocks (T* gives s ≥ nb). Every block is in the census
  with every choice of parts (atom3_census.py), and so are the disconnected sides made of blocks (§6). So whenever the
  census value of a statement is at least 1, the side has slack at least 1.

Together they close 4 more statements: **21 of 69**.

**SWAP: replace the other side by any small web** (`atom3b_swap.py`, log `results/atom3b_swap.log`). This generalises
STAR and TRI (§5). Let R′ be a connected class with at most 9 points, or G0 (a point plus an edge), so R′ has at least 3 points,
with three crossing parts of the complementary sizes. Glue X to R′ by the three crossing edges P_i ∪ P′_i. If
X + R′ is in Q and has fewer points than H, T* gives s(X + R′) ≥ 1. (If X + R′ were a 14-point block, X would have
14 − |R′| ≤ 11 points; the census holds all such X and already gives s(X) ≥ v. This is why a single point is not
allowed as R′ (Auditor).) Since
s(X + R′) = s(X) + s(R′) + 3 − 9t and t = min_S c_X(S) + c_R′(S^c) only grows with c_X,

    s(X) ≥ 9t − 2 − s(R′)      whenever the other side of the cut has more than |R′| points.

The script checks that X + R′ is in Q using only what is known about X: X is linear, sparse and F₇-free, its pair
parts are not co-edged, and δ_X ≥ d.
- *Linearity* is checked directly.
- *Sparsity* is checked for every set J of crossing edges, using δ_X ≥ d when the X-points of J are all the crossing
  points, and otherwise only that X is sparse (a single point gives 1).
- *F₇ and Q8* are checked by a backtracking search over every way a copy could use a gadget point. The rest of the copy
  is made of arbitrary X-edges, subject to the facts above, with fresh X points allowed. A gadget is used only when no
  such copy exists.

As a sanity check, the checker gives back the δ ≥ 3 conditions of TRI (sparsity) and STAR (F₇ through the line a1a2a3).

**Result.** 11 more statements close, so **32 of 69**. They come in two groups:
- *Co-optimality statements* (needing 3, 4 or 6). The gadgets are G0 (slack 4), the 6-point triangle of edges
  (slack 3), and the single edge for three pairs sharing a point at δ ≥ 4 (needing 6).
- *Three forced-kind statements* (needing 8, 8 and 9). The gadgets are the 5-point two-edge web (slack 8, t = 2) and a
  9-point slack-7 web.

Classes with 10 points add nothing. Like STAR and TRI, each swap is conditional on the other side having more than
|R′| points (3 to 9). When the other side is smaller, it is itself one of these small webs, and that case still needs
its own argument.

**Left: 37 statements.** Among them are the forced kind of §5 (no additive part, needing 8 or 9; tripod with a tight
set, needing 14 or 15) and the co-optimality statements at δ ≥ 3 or 4 whose best swap falls 1 to 3 short.
