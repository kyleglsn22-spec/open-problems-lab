# Atoms with a 3-edge cut: what the profiles say (notes 757-50, data and bookkeeping)

Status: data and bookkeeping only, **not a proof**. Nothing here closes a case. This file records where a
CUT2-style analysis of 3-edge cuts gets to, and which statement would finish it.

Setting: H is a smallest T* counterexample (`STRUCTURE.md`), assumed to be an atom (given F3: leafless, no cut
vertex, no 1- or 2-edge cut, n ≥ 29). Suppose V(H) = K ⊔ R with an edge inside each side and **exactly three**
crossing edges h1, h2, h3. The 21-point slack-1 atom of `NEGATIVE.md` §1 has such a cut (block | slack-7 piece).

## 1. The exact formula and the local bounds

Each crossing edge meets K in a *part* (one point or a pair) and R in the complementary part. For a side X and a set
S of crossing edges, c_X(S) is the least extra cost, over τ(X), of a transversal of X meeting the X-parts of S. Then

  τ(H) = τ(K) + τ(R) + t,  t = min over S of c_K(S) + c_R(S^c),  s(H) = s(K) + s(R) + 3 − 9t,

exactly as in Lemma CUT2 (`JOBA.md` §4) with three edges instead of two. `atom3_profiles.py` enumerates every
profile: the parts with their sharing pattern (linear), a cost function c on each side (monotone, unit steps, at
most the hitting number, constant under adding a part that contains a part already in S), and forced flags. A
profile **survives** if s(H) ≤ 0 is compatible with these lower bounds on s(K) and s(R), each a consequence of T*
or F3 below n:
- slack 0 only for unions of blocks, with Fact P (any ≤ 2 parts free, three parts cost ≤ 1);
- forced points: one costs 3 (FD), two cost 6 (Lemma 9), three or more cost 7 (F3, Theorem 10);
- representative deletion: 9 c_X(S) ≤ s(X) + 6|A| − e(A) for one point per part of S, e(A) ≥ ⌈|A|/3⌉;
- partial sub-webs: X plus any subset of the crossing edges, with the other side's points as new pendant points, is
  a smaller member of Q, so its slack is ≥ 0 (≥ 1 with a leaf).

**Result** (`results/atom3_profiles.log`): **9,934 profiles survive**, with least s(H) = 0 (3,696), −1 (6,100), −2
(72), −3 (66). So the local lemmas that close 2-edge cuts do not close 3-edge cuts.

## 2. What small pieces realise

`atom3_census.py` lists the profiles realised by actual sides: every connected Q8-free member of C with at most 11
points (any slack), those with 12 points and slack ≤ 7, and the ten blocks (7,283 classes, 7,950 profiles,
`results/atom3_census.log`). For each it records the least slack, and δ = the least |S| − e[S] over point sets S
containing all crossing points of that side. Sparsity of H across the cut needs **δ_K + δ_R ≥ 5** (a set S_K ∪ S_R
holding all three crossing edges has e = e[S_K] + e[S_R] + 3).

`atom3_phi.py` then asks, for every surviving profile, whether each side could have the least slack seen in the
census for a profile that dominates it (c at least as large pointwise, δ at least as large), with δ_K + δ_R ≥ 5
(`results/atom3_phi.log`). The answer depends entirely on what is assumed for profiles that **no census class
realises**:

| assumption for unrealised profiles | survivors with s(H) ≤ 0 |
|---|---|
| none (slack ≥ 0 only) | all 9,934 |
| slack ≥ 8 | 474 (456 at s(H) = 0, 16 at −1, 2 at −3) — **corrected to 906, see below** |
| impossible | 160, all at s(H) = 0 (−1 once the disconnected gadget G0 of §5 is counted) — **corrected to 184, see below** |

**Correction (2026-12-02).** `atom3_phi.py` looked profiles up in the cut's order of parts, while the census stores
each triple of parts in one order, so reordered profiles were missed. With the fix (`perm_close` in
`atom3_profiles.py`, closed under every reordering of parts and within pairs; `ATOM3B.md` §2, PR 4194, by the
census-assumption seat) the "slack ≥ 8" row has **906** survivors and the "impossible" row has **184**: the 160 STAR3
pencil profiles plus 24 of a new **bowtie** shape at s(H) = 0, t = 2 (K: points k1, k2 and
the pair {k3, k4}, all forced, s(K) = 7; R: pairs {r0, r1}, {r0, r2} and the point r3, all forced, s(R) = 8). Lemma
BOW (`ATOM3B.md` §4) reduces the bowtie to EDGE3: either R is the bowtie itself, or H is S1 with its bowtie blown up,
and both contain an EDGE3 configuration. §§5–7 below concern the pencil shape only and are unaffected. So, under the
census assumption (which remains open), 3-edge cuts still leave only EDGE3.

Reading:
- The 3-edge cut case **reduces to a family of statements "high cost on the crossing parts needs high slack"**:
  for example, "a member of Q with three points pairwise in no common minimum transversal, plus slack 1, is small".
  These are of the same kind as F3 ("three forced points need slack 7"), one level more general. Small pieces never
  realise the costly low-slack profiles that the survivors need, but nothing here proves they can't occur in large
  pieces.
- Even the strongest assumption leaves 160 profiles, at s(H) = 0 with the census as listed and at s(H) = −1 once the
  disconnected gadget G0 is counted (§5). A check on the most common family (K three points,
  R three pairs through one point, t = 1) glued the smallest realisations: they give 14-point blocks (slack 0, not a
  counterexample) or webs with an F₇. So s(H) = 0 with a 3-edge cut looks like "block-shaped" gluing and needs its
  own argument.
- A first gluing check without δ produced a non-sparse web (side K a single edge, the `EDGE3.md` situation). That is
  why δ is in the census.

## 3. Limits

- Sides of a 3-edge cut need not be connected. The census has only connected classes, so a disconnected side's
  profile is not looked up (it would combine the profiles of up to three components).
- 12-point classes enter only up to slack 7, and nothing above 12 points enters at all.
- Representative deletion assumes each crossing point has degree ≥ 1 inside its side (`e(A) ≥ ⌈|A|/3⌉`). The setting
  does not exclude a crossing point, inside a pair part, that lies only on crossing edges. (In §5 the assumption holds:
  every k_i and x_i lies in a minimum transversal of its side.)
- `atom3_phi.py` uses min(UNSEEN, census minimum), so in the "slack ≥ 8" row a census class of slack above 8 is also
  capped at 8. This is conservative.
- "Dominates" compares c and δ only. A census class that dominates a profile is not checked to glue into a member of
  Q with the other side.

## 4. What would close 3-edge cuts

A proof of the profile-slack statements behind the "impossible" row, plus an argument for the 160 profiles at
s(H) = 0. These sit next to F3 in `CONJB.md` and `CASEB.md`. Atoms with a 3-edge cut are therefore not easier than the
F3 leftovers, and an attack on atoms in general (4-edge-connected, n ≥ 29) cannot get round this either.

## 5. The 160 leftover profiles are one shape, and it reduces to EDGE3 or a blown-up block (hand argument, 757-51)

Status: hand argument, **unaudited**. It does not use the census. It handles one profile pair completely, namely the
only pair left in the "impossible" row.

**The shape.** All 160 survivors in the "impossible" row are a single profile pair (`results/atom3_star.log`), up to
labelling and swapping the sides:
- K meets the cut in three single points k1, k2, k3. Each one lies in some minimum transversal of K, but no two lie in
  a common one: c_K = 0 on singles, 1 on pairs, and 1 or 2 on all three.
- R meets the cut in three pairs through one hub y: {y, x1}, {y, x2}, {y, x3}. Each pair is met by some minimum
  transversal of R, no minimum transversal meets two pairs, and one extra point meets all three: c_R = 0, 1, 1.
- So the crossing edges are a pencil {k_i, y, x_i} at y, and t = 1.

This is the configuration of Lemma EDGE3 (`EDGE3.md`), with each side thickened. EDGE3 has K = the single edge
g = k1k2k3. Its other side is the gadget G0 = the point y plus the edge x1x2x3 (`CASEB.md` §9.3).

**Gadget G0 corrects the census.** G0 has 4 points, τ = 1 and slack 4. Its profile is exactly c_R, and its δ is 3
(4 points, 1 edge). The census lists only connected sides, so it missed G0 and reported slack 5 as the least for this
profile. With G0 counted, the same 160 profiles survive at s(H) = −1, for (s(K), s(R)) = (1, 4)
(`results/atom3_star.log`). This is the "disconnected sides" limit of §3 in action.

**Lemma STAR3.** Let H be a smallest T* counterexample with a 3-edge cut of this profile pair. Then s(H) ≥ −1, and
one of the following holds:
- (E) H has an edge of three degree-2 points whose other three edges form a pencil. That is K = g, or R = G0, which
  is the setting of Lemma EDGE3 with t = 1.
- (B1) s(K) = 1, s(R) = 5, s(H) = 0, and H is a 14-point block with its edge g blown up. More precisely, H′ = g + R +
  the pencil is a block whose all-degree-2 edge g has a pencil point. K ≠ g contains the edge k1k2k3, so |K| ≥ 18
  (because n ≥ 29).
- (B2) s(K) = 2, s(R) = 4, s(H) = 0, and H is the block S1 with its piece G0 (the point 0 and the edge
  {195, 212, 229}) blown up into a slack-4 star piece R ≠ G0. Here |K| = 10 and |R| ≥ 19.

*Proof.*

1. **Bounds on the side slacks.** Two points of K that lie in a common block, or in different blocks, of a union of
   blocks are co-optimal (Fact P, or independence). So K is not a union of blocks, and s(K) ≥ 1. The hub y lies in no
   minimum transversal of R (it would meet all three pairs), so y is forced. FD (`CASEB.md` §1) gives
   s(R) ≥ 3 + deg_R(y) + s(R − y). If s(R) = 3, then y is isolated in R and R − y is a union of blocks, so two of the
   x_i are co-optimal, which is a contradiction. So s(R) ≥ 4. Now s(H) = s(K) + s(R) + 3 − 9 ≤ 0 leaves
   (s(K), s(R)) ∈ {(1, 4), (1, 5), (2, 4)}. In particular s(H) ≥ −1.
2. **The two swaps.** Swap R→G0 means: replace R by G0 on y, x1, x2, x3. Swap K→g means: replace K by g on
   k1, k2, k3.
   - R→G0 keeps c exactly, so t stays 1. It changes the slack by 4 − s(R).
   - K→g gives c_g = (0, 0, 0, 1, 1, 1, 2) ≥ c_K pointwise, so t ≥ 1. And t ≤ c_g(∅) + c_R(all) = 1, so t stays 1.
     It changes the slack by 1 − s(K).
   - When the side is not already the gadget, both swaps lower the number of points: a 4-point R ≠ G0, or a 3-point
     K ≠ g, has a different profile.
3. **When each swap stays in Q.** Write e_K for "k1k2k3 is an edge of K" and e_R for "x1x2x3 is an edge of R". If
   both held, H would contain F₇ (pencil at y, transversals k1k2k3 and x1x2x3). So at most one holds.
   - *Linearity:* the pencil edges pairwise share only y, and each meets the new edge in one point.
   - *Q8:* the new x_i (or k_i) have degree 2. Q8 edges each hold exactly one twin of degree 3, so as in `CASEB.md`
     §9.3 no Q8 uses a gadget point or a pencil edge, and any Q8 lies in the unswapped side.
   - *F₇:* F₇ has minimum degree 2, so a copy through a gadget point uses both of its edges. It therefore contains the
     pencil and the new edge, and its fifth line is the opposite transversal. So R→G0 creates F₇ exactly when e_K
     holds, and K→g exactly when e_R holds.
   - *Sparsity:* for a set made of S_K inside K and U inside the gadget, the condition reduces to
     (|S_K| − e[S_K]) + (|U| − e[U]) − (number of pencil edges inside) ≥ 2. The worst case uses all three pencil edges.
     For R→G0 it needs δ_K ≥ 2, which always holds (K is sparse and S_K has at least 3 points). For K→g it needs
     δ_R ≥ 3, which holds whenever δ_K = 2, because δ_K + δ_R ≥ 5. Under e_K, δ_K = 2.
   - So R→G0 is legal iff not e_K, and K→g is legal iff not e_R and δ_R ≥ 3. In particular K→g is legal under e_K.
4. **Minimality.** Swapped webs have fewer points. Slack < 0 contradicts minimality. Slack 0 forces a union of blocks.
   The swapped web is connected (every component of a side contains a crossing point), so it is a single 14-point
   block.
5. **Case (1, 4), s(H) = −1.** Under not e_K, R→G0 gives slack −1 unless R = G0. Under e_K, K→g gives −1 unless K = g.
   So K = g or R = G0, which is case (E).
6. **Case (1, 5).** Under not e_K, R→G0 gives slack −1, a contradiction. So e_K holds and K→g is legal, giving slack 0.
   Then either K = g (case E) or H′ = g + R is a 14-point block, which is case (B1).
7. **Case (2, 4).** Under e_K, K→g is legal and gives slack −1 (K ≠ g, since s(g) = 1), a contradiction. So not e_K,
   and R→G0 gives slack 0. Then either R = G0 (case E) or K + G0 is a block with a pencil point of degree 3. Among the
   13 all-degree-2 edges of the ten 14-point sets in `../slack/blocks.py` (nine blocks up to isomorphism: MT is
   isomorphic to S5), only one has a degree-3 pencil point: S1, at point 0, with edge
   {195, 212, 229} (`results/atom3_star.log`). That is case (B2). ∎

**Reading.**
- With the strongest census assumption, 3-edge cuts in atoms come down to three things:
  - the EDGE3 configuration (`EDGE3.md`: its corollary, a T7 with s(H) ≥ −1, is conditional on GAD; `GAD.md` §G8 proves GAD in the CASEB hull setting, and whether it carries over here is not checked);
  - the 14-point blocks with one degree-2 edge or one G0 blown up into a larger piece of equal slack and profile;
  - the disconnected-side profiles that the census does not list.
- The blown-up blocks are the "block-shaped gluing" seen in §2. A further lemma would be needed to show that a blown-up
  block is never a T* counterexample.

## 6. Most blown-up blocks contain a second EDGE3 edge (757-52, hand argument plus block check)

Status: short hand argument plus a finite check on the blocks (`atom3_star.py`, `results/atom3_star.log`), **unaudited**.

**Lemma STAR3+.** In cases (B1) and (B2) of Lemma STAR3, H still has an edge of three degree-2 points (so Lemma EDGE3
applies to it), except in case (B1) on the block S5 (or MT, which is isomorphic to S5) with g = {152, 536, 920}, and on
S8 with g = {499, 504, 509}.

*Proof.*
- In (B1), H′ = B is a block and H comes from B by replacing g with K. Every edge of B that avoids the points of g is
  an edge of H. Each of its points keeps all its edges, which are edges of R or pencil edges. So it keeps its degree.
- In (B2), H comes from S1 by replacing G0 = {0} ∪ {195, 212, 229} with R. The same holds for every edge of S1 that
  avoids G0.
- The block check lists, for each of the 13 all-degree-2 edges g with a pencil point y, the other all-degree-2 edges
  of the same block that avoid g and y.
  - Blocks S1, S2, S3, S4 and S7 have two such edges each, and each avoids the other edge and its pencil point. So any
    blow-up of one leaves the other in H, still with three degree-2 points. Its points keep exactly the same edges,
    so the three other edges at it still form a pencil in H, which is the form EDGE3 needs. (The script also asks the
    second edge to avoid the pencil point y. That is not needed, because y keeps its edges too, and it removes nothing
    here.)
  - For (B2), the second edge of S1 is {408, 454, 500}, which avoids G0.
  - MT/S5 and S8 have only one all-degree-2 edge.
∎

**Reading.** Under the strongest census assumption, a 3-edge cut in a smallest T* atom now leaves only two things:
- an EDGE3 configuration somewhere in H (`EDGE3.md`, not closed);
- H = S5 or S8 with its single all-degree-2 edge blown up into a slack-1 piece K. Here |R| = 11 is fixed, K contains
  the edge k1k2k3, and |K| ≥ 18.

## 7. Blown-up blocks are dead (757-53, hand argument, uses F3)

Status: hand argument, **unaudited**. It uses F3 (`STRUCTURE.md`), which the whole atom case assumes, together with T*
below n, Fact P, Lemma 8 and Theorem 10.

**Lemma BLOW.** Case (B1) of Lemma STAR3 cannot occur, for any block. So, under the strongest census assumption, the
pencil shape of a 3-edge cut in a smallest T* atom leaves only the EDGE3 configuration (the bowtie of `ATOM3B.md`
reduces to EDGE3 by Lemma BOW; see the correction in §2).

*Setting.* In (B1), e_K holds: g = k1k2k3 is an edge of K. So H contains the block B = g + R + pencil on 14 points,
and K ≠ g. Put K′ = K − {k1, k2, k3}, on all the remaining points: a point that the deletion isolates stays in K′ as a single-vertex component of slack 3, which is what makes the slack identities below exact. Put d_i = deg_K(k_i) ≥ 1. Each edge of K at k_i other than g is
{k_i, u, v} with u, v ∈ K′ (linearity). Call these edges the *bundle* A_i, with a_i = d_i − 1 edges, and put
e_att = Σ a_i. Every component of K contains some k_i, so K ≠ g gives e_att ≥ 1. The k_i are pairwise in no common
minimum transversal of K (c_K = 1 on pairs).

*Proof.*
1. **Two k's out.** k_i lies in a minimum transversal T of K, so T − k_i covers K − k_i − k_j, and
   τ(K − k_i − k_j) ≤ τ(K) − 1. It is not τ(K) − 2, because adding k_i and k_j to such a transversal would give a
   minimum transversal through both. So s(K − k_i − k_j) = 1 − 6 − (d_i + d_j − 1) + 9 = 5 − d_i − d_j. T* gives
   d_i + d_j ≤ 5. (Isolated points again stay as slack-3 components. Each one would lower this value by 3, which only
   strengthens the bound, and in the equality case of step 2 it means there are none.)
2. **The sum is not 5.** Suppose d_i + d_j = 5. Then M0 = K − k_i − k_j has slack 0, so it is a union of b blocks
   (an isolated point would have slack 3), and τ(K) = 6b + 1. Now look for a transversal {k_i} ∪ T0 with T0 a
   minimum transversal of M0 that contains k_l (the third point) and meets the pair of every edge of A_j:
   - The items to place are k_l and the d_j − 1 ≤ 3 pairs. Each item goes to a block that contains it, at most two
     items per block.
   - Sparsity of K on a block plus k_j (15 points, at most 13 edges) allows at most one pair inside a single block.
     So the most any one block is forced to take is k_l plus one pair, which is 2.
   - With at most 4 items in total, Hall's condition holds for every set of blocks.
   - Fact P then gives each block a minimum transversal through its assigned points.

   The union covers K: g and A_i through k_i, A_j through the pairs, and M0. It has 6b + 1 = τ(K) points and
   contains k_i and k_l, which contradicts c_K = 1 on pairs. So d_i + d_j ≤ 4 for every pair.
3. **Three k's out.** τ(K′) = τ(K) − Δ with Δ ∈ {1, 2, 3}. Δ = 3 would give a minimum transversal through all three
   k's. So s(K′) = 1 − 9 − (Σ d_i − 2) + 9Δ = 9Δ − 6 − Σ d_i. Since K′ has e_att = Σ d_i − 3 fewer edges than K
   apart from g, this reads s(K′) + e_att = 9(Δ − 1). As e_att ≥ 1, Δ = 2 and **s(K′) + e_att = 9**.
4. **The cut between B and K′.** Write ρ(I) for the least extra cost, over τ(K′), of a transversal of K′ that meets
   the pair of every edge in the bundles A_i, i ∈ I.
   - A transversal of H restricts to one of B and one of K′. A bundle edge is covered through its k_i or inside K′.
   - By Fact P, any two of the k's lie in a common minimum transversal of B. Let β = c_B(all three).
   - So τ(H) = τ(K′) + 6 + min(β, min_i ρ({i})), and s(H) = s(K′) + e_att − 9 min(β, min_i ρ({i})).
   - Then s(H) ≤ 0 forces ρ({i}) ≥ 1 for each i, so every bundle is non-empty and d_i ≥ 2. With step 2 this gives
     **d = (2, 2, 2)**: each A_i is a single edge {k_i, u_i, v_i}, e_att = 3 and s(K′) = 6.
5. **Too many forced points.** ρ({i}) ≥ 1 with a single edge means no minimum transversal of K′ meets {u_i, v_i}, so
   u_i and v_i are forced in K′. The three pairs are different (two equal pairs would break linearity), so K′ has at
   least three forced points, at slack 6.
   - By Lemma 8, forced points spread over two or more components cost at least 3 + 5 = 8 > 6. So they sit in one
     component M with s(M) ≤ 6.
   - Theorem 10 then gives s(M) = 6, and F3 allows at most two forced points there. This is a contradiction. ∎

**Data.**
- Gluing every connected slack-1 class up to 11 points into S1, S5 and S8 in place of g (`glue_test`, not committed)
  finds no piece K ≠ g whose edge has three pairwise non-co-optimal points. So the lemma is not tested on data, and it
  rests on the hand argument alone.

**Reading.**
- Combined with STAR3 and STAR3+: under the strongest census assumption (unseen profiles impossible), every 3-edge cut
  in a smallest T* atom produces the EDGE3 configuration, i.e. an edge of three degree-2 points with a pencil (the
  bowtie shape found on 2026-12-02 reduces to it by Lemma BOW, `ATOM3B.md` §4; see §2).
- What is left for 3-edge cuts:
  - (i) the census assumption, i.e. the "high cost needs high slack" profile statements, plus disconnected sides;
  - (ii) EDGE3 itself.

## 8. EDGE3 in an atom: why GAD is not available, and the star case at s(H) = −1 (757-54, hand argument, uses F3)

Status: hand argument, **unaudited**. It uses F3, T* below n, Fact P, Lemmas 8, 11 and 12 and Theorem 10, plus n ≥ 29.

**GAD does not transfer.**
- In the EDGE3 setting, H = B + the edge g = k1k2k3 of three degree-2 points + the edges {k_i} ∪ P_i.
- That is exactly the tripod web R⁺⁺ of `GAD.md` §G8, built on R = B. So G8's step "apply T* to R⁺⁺" would apply T* to
  H itself. G8 cannot be used here, and the EDGE3 corollary stays conditional.
- The non-star shapes (N = 5, 6) are among the profiles that §2 needs the census assumption for. The star (N = 4,
  pairs through one point y) is the leftover of §§5–7.

**Setting (the star leftover).** K = g, R = B, the pencil {k_i, y, x_i}, t = 1, and x1x2x3 is not an edge of B (else
F₇). By STAR3, step 1, y is forced in B and s(B) = 5 + s(H) ∈ {4, 5}.

**Lemma E4 (the case s(B) = 4, i.e. s(H) = −1).** Here H is the following, and nothing else:
- a sub-web M′ = H − {x1, x2, x3, y, k1, k2, k3} with s(M′) = 7;
- three points a, b, c forced in M′;
- the edges x1x2a, x1x3b, x2x3c, the pencil, and g;
- so y has degree 3 and each x_i has degree 3.

Moreover, either two of a, b, c share an edge of M′, or M′ + abc is not in Q.

*Proof.*
1. **deg_B(y) ≤ 1.** y is forced, so τ(B − y) = τ(B). Then s(B − y) = 4 − 3 − deg_B(y) ≥ 0, with isolated points kept
   as slack-3 components.
2. **deg_B(y) = 1 is impossible.**
   - Let the edge be {y, p, q}. Then B − y has slack 0, so it is a union of blocks with no isolated point. By
     linearity p, q are not x's.
   - Pick two x's and the pair {p, q} as items, at most two per block, and use Fact P. This gives a minimum
     transversal of B − y, hence of B, through two x's. It meets two of the pairs {y, x_i}, which the star profile forbids (c_R = 1 on pairs: no minimum transversal of B meets two pairs, the "regime (I)" condition of `CASEB.md` §8.3).
   - Hall's condition fails for every choice of two x's only if x1, x2, x3, p, q all lie in one block X. Then H is
     connected only if B − y = X, so n = 14 + 1 + 3 = 18 < 29.
3. **deg_B(y) = 0.** Then M = B − y has slack 1. The x's are pairwise in no common minimum transversal of M, each lies
   in one, and x1x2x3 is not an edge.
   - **PAIR-E holds under F3.** Suppose a pair does not share an edge. Lemma 11 makes one of them a leaf, p with edge
     pab. Lemma 12 then gives L = M − p of slack 6 with a, b, q forced in L. That is three forced points at slack 6,
     which Lemma 8 (spread cost ≥ 8), Theorem 10 and F3 rule out.
   - So the x's pairwise share edges. They are not on one edge, so linearity gives three edges x1x2a, x1x3b, x2x3c.
4. **Degrees.**
   - With d_i = deg_M(x_i) ≥ 2: deleting x_i and x_j drops τ by exactly 1 (as in §7, step 1), so
     s(M − x_i − x_j) = 5 − d_i − d_j and d_i + d_j ≤ 5.
   - Suppose a sum is 5. Then M − x_i − x_j is a union of blocks. The items are x_l and the d_j − 2 ≤ 1 pairs of x_j's
     edges other than x_ix_j· and x_jx_l·. Fact P puts them in a minimum transversal T0, and {x_i} ∪ T0 is a minimum
     transversal of M through x_i and x_l. That is a contradiction.
   - So **d = (2, 2, 2)**.
5. **Three out.** M′ = M − {x1, x2, x3} loses the three triangle edges, so s(M′) = 1 − 9 − 3 + 9Δ with Δ ∈ {1, 2}.
   - Δ = 3 would give a minimum transversal through all three x's. Δ = 1 gives slack −2. So Δ = 2 and s(M′) = 7.
   - If c lay in a minimum transversal T0 of M′, then T0 + x1 would cover M with τ(M) − 1 points. So c is forced, and
     likewise a and b. They are distinct, by linearity.
6. **The extra edge.** If a, b, c pairwise share no edge of M′ and M′ + abc ∈ Q, then τ rises by 1 (the triple is
   forced), and s(M′ + abc) = 7 + 1 − 9 = −1. That web has n − 7 points, which contradicts minimality. ∎

**Reading.**
- **Update (757-63, `ATOM3C.md` §4): Lemma E4's configuration does not exist.** T0 ∪ {x1, x2} is a transversal of M
  through two x's, so Δ ≤ 1 and s(M′) ≤ −2, against T\*. Step 5 above wrongly allowed Δ = 2. The s(H) = −1 star case
  is closed without Conjecture B.
- *(Superseded by the update.)* ~~The star leftover at s(H) = −1 is exactly Conjecture B at equality: a forced triple
  at slack 7 whose added edge is blocked (or adjacent).~~
- Conjecture B (`README.md`) is open in general. On data it holds up to 12 points. Its equality cases include the
  7-point trees, ten of the twelve 9-point slack-7 classes (the other two have every forced triple adjacent) and a
  27-point web (`ATOM3C.md` §5).
- *(Superseded by the update.)* ~~Proving Conjecture B as stated would not close this case; what closes it is an
  equality characterisation, since here M′ has at least 22 points.~~ No such characterisation is needed, and the
  27-point web shows "equality only on small webs" is false anyway.
- The case s(B) = 5 (s(H) = 0) is not treated here.

## 9. EDGE3 star case at s(H) = 0: partial (757-55, hand argument)

Status: hand argument, **unaudited**. Uses T* below n, Fact P, Lemmas 9 and 14, and n ≥ 29 with the atom's lack of
1-edge cuts. Setting as in §8, now with s(B) = 5, so s(H) = 0. y is forced in B, so s(B − y) = 2 − deg_B(y) ≥ 0, and
deg_B(y) ∈ {0, 1, 2}. Isolated points are kept as slack-3 components throughout.

**(a) deg_B(y) = 2 is impossible.**
- B − y has slack 0, so it is a union of blocks with no isolated point.
- Look for a minimum transversal of B − y through two x's that meets both y-pairs; it would be a minimum transversal
  of B meeting two pairs {y, x_i}. The items are two x's and the two y-pairs. By sparsity, a block plus y (15 points,
  at most 13 edges) holds at most one whole y-pair.
- Choosing the two x's freely, Hall's condition fails only if x1, x2, x3 and one y-pair all lie in one block X.
- Any other block would then hang on the other y-edge alone (also when that edge's pair is split between X and another
  block), which is a 1-edge cut. So B − y = X and
  n = 14 + 1 + 3 = 18 < 29.

**(b) deg_B(y) = 0: the x's span at most one edge.**

Here M = B − y has slack 2. Its minimum transversals are those of B, so the x's are pairwise in no common one and each
lies in one. Write d_i = deg_M(x_i) and e2 for the number of pairs of x's that share an edge. In H each x has degree
d_i + 1 ≥ 2, so d_i ≥ 1.
- **Key step.** τ(M − x_i) = τ(M) − 1, and the other two x's are forced in M − x_i: a minimum transversal of M − x_i
  through x_j, plus x_i, would be a minimum transversal of M through both. Also s(M − x_i) = 8 − d_i.
  - If the other two x's share no edge, Lemma 9 gives 8 − d_i ≥ 6, so d_i ≤ 2.
  - If they share one, Lemma 14 gives 8 − d_i ≥ 7, so d_i ≤ 1.
- **e2 = 3** (triangle). Each d_i ≤ 1, but each x lies on two triangle edges. Contradiction.
- **e2 = 2** (edges x1x2a, x1x3b). The key step gives d2 = d3 = 1 and d1 = 2. Put M′ = M − {x1, x2, x3}.
  - x1 covers every edge at the x's, so τ(M) ≤ τ(M′) + 1. Δ = 0 would give slack −9, so Δ = 1, s(M′) = 2 − 9 − 2 + 9 = 0,
    and M′ is a union of blocks.
  - Fact P gives a minimum transversal of M′ through a and b. It covers M with τ(M) − 1 points. Contradiction.
- **e2 = 1** (edge x1x2a). The key step gives d3 = 1 (edge x3cc′) and d1, d2 ≤ 2. Write Δ = τ(M) − τ(M′) ≤ 2.
  - Δ = 1 forces d = (1, 1, 1) and s(M′) = 0. Then Fact P (a and c) covers M with τ(M) − 1 points. Contradiction.
  - So Δ = 2. If d2 = 1, then T0 ∪ {x1, x3}, with T0 any minimum transversal of M′, is a minimum transversal of M
    through two x's. So d2 = 2, and likewise d1 = 2.
  - No minimum transversal of M′ meets the pair {u_i, v_i} of x_i's other edge (i = 1, 2). Those four points are
    forced in M′, at least three of them distinct, and s(M′) = 12 − 5 = 7.
- **e2 = 0.** The key step gives every d_i ≤ 2. Here Δ = 1 would give slack 2 − Σd < 0, so Δ = 2 and
  s(M′) = 11 − Σd ∈ {5, 6, 7, 8}.
  - For each l, no minimum transversal of M′ meets every pair of x_l's edges, else T0 ∪ {x_i, x_j} would work.
    When d_l = 1, that pair is forced in M′.

**Left open at s(H) = 0.**
- deg_B(y) = 1.
- deg_B(y) = 0 with e2 = 1: M′ at slack 7 with four forced points in two edge-free pairs.
- deg_B(y) = 0 with e2 = 0: M′ at slack 11 − Σd, with each x's bundle of pairs unmeetable by a minimum transversal.

Like §8, these are Conjecture-B/F-type statements: forced structure at slack 5 to 8 on M′, which has at least 22
points.

## 10. EDGE3 star case at s(H) = 0, hub degree 1: the exact open statement (757-56, reformulation and data)

Status: **no proof**. This records what the case is, with idea-seat input (on-call answer, unaudited) and two data
checks. Setting: §9 with deg_B(y) = 1. Let ypq be the hub's edge in B, and M = B − y, which has slack 1 and
τ(M) = τ(B). The minimum transversals of B are exactly those of M that meet {p, q} (call these *good*).

**This is the block case.** In 11 of the 12 all-degree-2 edges of the blocks, the hub has degree 1 in B
(`atom3_hub1.py`, `results/atom3_hub1.log`). There M has 10 points and τ(M) = 4, and e2 ∈ {1, 2, 3}. So no argument
that only looks near the gadget can close this case. It needs n ≥ 29, or input of F3 type.

**Facts** (idea seat; each a short argument):
1. Cost of the gadget. Let T be a transversal of M, a the number of x's it holds, and b = [T meets {p, q}]. Covering
   ypq, the pencil and g costs 2, or 1 when b = 1 and a ≥ 2. So the x's are exclusive among good transversals.
2. Lemma EC on the edge ypq gives τ(H − ypq) = τ(M) + 1. Without ypq the gadget costs 1 as soon as a ≥ 2. So **some
   minimum transversal of M contains two x's**, and it misses p and q.
3. M is connected. Only four edges leave M, and a component needs at least 3 of them.
4. PAIR-E holds in M under F3, as in §8 step 3. So any two of x1, x2, x3, p, q that share no edge of M lie in a common
   minimum transversal of M.
5. In B − x_i, the points y, x_j, x_l are forced, at slack 11 − d_i. So d_i ≤ 4, by Theorem 10 and F3.

**The open statement (HT5).** Call a connected slack-1 member M of Q, with points x1, x2, x3, p, q, an HT5 web if:
- p and q share no edge, and x1x2x3 is not an edge;
- each x_i lies in a minimum transversal that meets {p, q};
- no minimum transversal that meets {p, q} holds two x's.

Then the hub-degree-1 case at s(H) = 0 is impossible in an atom **if every HT5 web has at most 24 points**
(n = |M| + 4 ≥ 29). Only this direction is shown. A weaker target also suffices: HT5′, which is HT5 plus facts 2 and 5. Conjecturally, HT5 webs are exactly the 10-point block remnants. This is a "point hard triple"
statement at slack 1: the six triples {x_i, x_j, r}, r ∈ {p, q}, never lie together in a minimum transversal.

**Data** (`atom3_ht5.py`, `results/atom3_ht5.log`): among all 6,946 connected Q8-free classes up to 11 points, the
only slack-1 classes with at least 5 points have 10 points. There are five of them, and four are HT5 webs. This is
consistent with the conjecture but covers very little; a check on the near-tight slack-1 classes up to 28 points is
the natural next test.

## 11. HT5 webs beyond block remnants, but sparsity blocks every example (757-57, data and a sharper target)

Status: **data plus a one-line count, no proof**. Setting as in §10.

**Sparsity of the gadget (exact).** Put H = M + y + ypq + g + the pencil. For S ⊆ V(M) containing x1, x2, x3, p, q,
the set S ∪ {y, k1, k2, k3} has |S| + 4 points and e_M(S) + 5 edges. For this set of |S| + 4 points, C needs
e ≤ |S| + 2, so

> H is sparse only if **no tight set of M** (a set S with e_M(S) = |S| − 2) contains all five of x1, x2, x3, p, q.

Other sets cannot break sparsity: if S holds a of the x's and b = [p, q ∈ S], adding all four gadget points adds
a + b + 1 edges, and e_M(S) + a + b + 1 > |S| + 2 needs a + b = 4; adding fewer gadget points adds fewer edges per
point. Also, for an HT5 web the gadget always costs 2 (no good minimum transversal holds two x's), so
τ(H) = τ(M) + 2 and s(H) = s(M) + 12 + 5 − 18 = 0. So the hub-degree-1 case needs an HT5 web M whose extension H is
in Q (sparse, F₇-free, Q8-free; no realisability needed) and is an atom; conversely, any such H on at least 29 points would be a
slack-0 atom, a counterexample to the atom statement. The size bound in HT5 is one way to rule this out; sparsity is
another.

**Data** (`atom3_ht5_sparse.py`, `results/atom3_ht5_sparse.log`), over the slack-1 cells of the near-tight catalogue
(`../tight/`; all Q8-free connected classes, realisable or not, in (10,7,4), (12,10,5), (17,13,7), (19,16,8); the 34,831-class cell
(21,19,9) was never scanned):
- **§10's side remark is wrong; HT5 itself is not refuted.** HT5 webs exist at 12 points (87 classes,
  187 configurations) and 19 points (16 classes, 32 configurations), not only as 10-point block remnants. These sizes
  are below 25, so HT5's bound stands; what fails is the remark that HT5 webs are exactly the block remnants.
- **Every one of the 219 configurations at 12 and 19 points has all five points inside a 12-point tight set**, so
  the gadget breaks sparsity and H is not in C. The 12-point cases are trivial: a (12,10,5) class has e = n − 2, so
  M itself is the tight set. The non-trivial evidence is the 16 classes at 19 points. The data stops at 19 points,
  while HT5 and HT5″ concern |M| ≥ 25. (An unaudited side check, with no script in the repo, also found the first 101
  12-point H's MONO-BAD; §11 does not need it.)
- The 10-point webs (block remnants) have no such tight set, and there H is the 14-point block, which is allowed.
- *Revision (757-60).* The first version kept only REAL classes, but Q needs no realisability. Including the Q8-free
  MONO-BAD classes raises the 12-point counts from 79 classes / 170 configurations to 87 / 187 (the 19-point counts are
  unchanged); every configuration still lies in a 12-point tight set.

**Addendum (757-65, data): the 19-point examples also fail the atom condition.** In every one of the 32
configurations at 19 points, the 12-point tight set Z holding the five points is a (12,10,5) web of slack 1, joined to
the other 7 points of M by exactly **2 edges** (`atom3_ht5_cut.py`, `results/atom3_ht5_cut.log`). All gadget edges lie
inside Z ∪ {y, k1, k2, k3}, so those 2 edges are also a 2-edge cut of H, and H is not an atom. In general: if M has a
cut of at most 2 edges with all five points on one side and a nonempty other side, H has the same cut. So in §10's
setting the five points sit in no tight set of M **and** behind no ≤ 2-edge cut of M. On the data, every 19-point
example fails both (its 12-point tight set is unique, Auditor's check), and the 12-point examples fail the tight-set
condition (there the tight set is all of M, so there is no cut).

**Sharper target (HT5″).** In a connected slack-1 member M of Q on at least 25 points, every HT5 configuration
x1, x2, x3, p, q lies in a tight set. This, or HT5, or a realisability argument for H, closes the hub-degree-1 case.
HT5″ is the statement the data supports; it says the five points always sit in a dense 12-point-type piece.

**21-point data (757-69, seat 36).** Over all 25,589 Q8-free classes of the slack-1 cell (21,19,9) (D = 5 complete by I11),
544 classes carry HT5, with 1,088 configurations; every one has its five points in a 12-point tight set Z (τ(Z) = 5,
slack 1), so HT5″ holds on all data up to 21 points. The 2-edge-cut pattern of the 19-point cases does NOT persist: for
the first-found Z, 568 configurations have 2 leaving edges, 240 have 3 and 280 have 4. So the tight set, not the cut, is
the robust obstruction. (`atom3_ht5_21.py`, `results/atom3_ht5_21.log`; 9,242 of the 34,831 classes contain Q8 and are dropped.)

## 12. Data on the §9(b) residues (757-60, data only)

Status: **data, no proof**. Setting: §9(b), the EDGE3 star at s(H) = 0 with hub degree 0. Here M = B − y has slack 2
and three points x1, x2, x3 that pairwise lie in no common minimum transversal, each lie in one, and do not form an
edge. The open residues are e2 = 1 with d = (2, 2, 1) and e2 = 0.

**Data** (`atom3_res9.py`, `results/atom3_res9.log`): every such triple in the slack-2 cells of the near-tight
catalogue (all Q8-free connected classes, realisable or not, since Q needs no realisability, in (8,5,3), (10,8,4),
(15,11,6), (17,14,7); 7,346 distinct classes). The
search does not impose the degree or e2 conditions, so it is broader than the residues.
- There is exactly **one** such triple, in one 10-point class, with e2 = 1 and degrees (1, 2, 2), the shape of the
  e2 = 1 residue. Adding the gadget (hub, pencil, g) gives 14 points, 12 edges and τ = 6, so slack 0; it is isomorphic to
  block S1 (Auditor's check). This is the block example again (n = 14 < 29).
- None at 15 or 17 points (30 and 7,244 classes), and **no e2 = 0 triple at all**.

**Limits.** The catalogue lists connected classes only, while M may be disconnected (up to three components, one per
pencil edge). The data stops at 17 points, and the residues concern M on at least 25 points. It supports the guess
that both residues are block-only, but proves nothing for large M.

## 13. HT5″ as a proof problem: what a proof must look like, three partial lemmas, shape data (757-71, hand arguments, unaudited)

Status: **no proof of HT5″**. Hand arguments from the idea seat, unaudited, plus one data script. Setting and
notation as in §§10–11: M is connected of slack 1, B = M + y + ypq has slack 5, H = M + gadget has slack 0, and T\*
holds below |H| = |M| + 4. Write τ = τ(M), d_i = deg_M(x_i), e2 for the number of co-edged pairs of x's, E_x for the
number of edges of M that meet {x1, x2, x3} (so E_x = Σ d_i − e2), and M′ = M − {x1, x2, x3}. A minimum transversal
of M is *good* if it meets {p, q} and *bad* otherwise. Two flags:
- μ = the largest number of x's in one minimum transversal of M. Fact 2 of §10 gives μ ≥ 2, and τ(M′) = τ − μ.
- G3 = "some good transversal of M of size τ + 1 holds all three x's" (equivalently, some good transversal of M′ has
  size τ − 2).

A minimum transversal of H holds all three x's exactly when μ = 3 or G3 holds. If some x_i has every edge through
another x (so e2 ≥ 2), then μ = 2 and G3 fails: remove x_i from such a transversal.

**13.1 Tight sets are closed under unions that share two points.** If S, T are tight (e = size − 2) and
|S ∩ T| ≥ 2, then e(S ∪ T) ≥ e(S) + e(T) − e(S ∩ T) ≥ |S| + |T| − 4 − (|S ∩ T| − 2) = |S ∪ T| − 2, so S ∪ T is
tight. Two consequences.
- HT5″ follows if three of the hard triples, for instance {x1, x2, p}, {x1, x3, p}, {x1, x2, q}, each lie in a tight
  set.
- HT5″ follows if case (b) of Lemma HT5-DEG (a tight set of M − x_i through x_j, x_l, p, q) holds for two values of i.

**13.2 Which deletions can help (remark, not a theorem; corrected in 757-72).** A deletion argument applies T\* to
H − R, and its only use of the sparsity of H is that H − R is in Q.
- If R meets the five points or the gadget, or the inequality is about M alone (the degree bounds of §§9–10, Lemma
  HT5-DEG's count), the same inequality holds in the 12-, 19- and 21-point examples of §11, where H is not sparse. Such
  steps cannot prove HT5″ by themselves.
- *Correction.* The first version said that no deletion can work. That was too strong. If R ⊆ M avoids a tight
  set K that holds the five points (for example R = M − K), then H − R keeps K and the whole gadget, and in the
  examples it stays non-sparse, so T\* on H − R does see the
  sparsity of H. Lemma PATCH (`tournament/proposals-A-geometry.md`, Proposal 2; audited with PR 4584) is of this kind:
  for a self-covering set Y off the five points with 9|I| ≤ 3|Y| + e(Y), the gadget's component of H − Y is a block.
- The same file adds the intersection half of 13.1: tight sets sharing two points are closed under intersection, and a
  tight set absorbs any edge with two points in it, so maximal tight sets meet pairwise in at most one point.
- Relation of the two targets (idea seat, unaudited). In a least counterexample, Lemma 0 already gives
  9|I| ≥ 3|Y| + e(Y) for every self-covering Y, so "M has a cheap patch off the five points" is a restatement of the
  case, not a reduction. If K is a tight set through the five points with s(K) = 1 = s(M) and R = M − K, then
  s(M) = s(K) + 3|R| + e(R) − 9(τ(M) − τ(K)), so R is a cheap patch exactly when the edges meeting R can be covered
  from inside R with τ(M) − τ(K) points. So PATCH-HT5 is HT5″ plus "the rest covers itself".
- Data (idea seat run of `tournament/critic-work/patch21.py` on the whole cell (21,19,9), D ≤ 5): all 1,088 HT5
  configurations (544 classes) have a cheap patch, always of type (|Y|, e(Y), |I|) = (9, 9, 4).

**13.3 Lemma T3 (three out, add an edge).** Suppose μ = 2 and E_x ≥ 3. Then s(M′) = 10 − E_x, and for every triple f of points
of M′ that no minimum transversal of M′ meets, one of these holds: two points of f share an edge of M′; f lies in a
tight set of M′ (which is a tight set of M); or M′ + f contains F₇ or Q8.
- *Proof.* τ(M′) = τ − 2 gives s(M′) = 1 − 9 − E_x + 18. Otherwise M′ + f is in Q, has τ(M′) + 1, and slack
  10 − E_x + 1 − 9 = 2 − E_x ≤ −1, since E_x ≥ 3. ∎
- On the hypothesis E_x ≥ 3 (gap found by the Auditor). Every d_i ≥ 1, so E_x ≥ 2. E_x = 2 with e2 = 2 cannot
  happen: the centre x1 would cover every edge at the x's, and a minimum transversal through two x's (Fact 2 of §10)
  would shrink to one of size τ − 1. So the only excluded case is d = (1, 1, 1) with e2 = 1, where M′ + f has slack
  0 and the conclusion weakens to "or M′ + f is a union of blocks". E_x ≥ 3 holds in all 240 data configurations.
- If G3 fails, then p and q are in no minimum transversal of M′ (a minimum transversal of M′ through p or q is a G3
  witness).
- Example: the triangle case e2 = 3 with d = (2, 2, 2) and edges x1x2a, x1x3b, x2x3c. A minimum transversal T0 of M′
  through a would give the transversal T0 + x3 of M, of size τ − 1. So a, b, c, p, q are in no minimum transversal
  of M′, and every triple of them falls under the lemma. If they all lie in one tight set S of M′, then
  S + {x1, x2, x3} gains three points and three edges, so it is tight and holds the five points.

**13.4 Lemma MERGE3 (merge the three x's inside B).** Suppose e2 ≤ 1, μ = 2 and G3 fails (that is, no minimum
transversal of H holds all three x's). Let W be M′ plus two new points y, z and the edges ypq, {z} ∪ P for every
edge x_l ∪ P of M with P ⊆ M′, and, when e2 = 1 with shared edge x_i x_j a, the edge {y, z, a}. Then W is not in Q.
- *Proof.* W has |M| − 1 points and |E(M)| + 1 edges. Let U be a transversal of W and T = U ∩ M′.
  - y, z ∉ U: T is good and covers every pair P and the point a, so T is a transversal of M and |U| ≥ τ.
  - z ∈ U, y ∉ U: T is a good transversal of M′, so |T| ≥ τ − 1 as G3 fails.
  - y ∈ U, z ∉ U: T covers every pair P, so T + x_i is a transversal of M and |T| ≥ τ − 1.
  - y, z ∈ U: |T| ≥ τ(M′) = τ − 2.
  So τ(W) ≥ τ and s(W) ≤ 3(|M| − 1) + |E(M)| + 1 − 9τ = −1, against T\* if W is in Q. ∎
- W can fail to be in Q by linearity (two residual pairs share a point, or a pair is co-edged in M′), by sparsity, or
  by F₇/Q8. The lemma needs e2 ≤ 1 because y and z can share only one edge.

**13.5 Data** (`atom3_ht5_shape.py`, `results/atom3_ht5_shape.log`; the slack-1 cells of the near-tight catalogue,
10, 12 and 19 points, 240 configurations: 21 at 10 points, 187 at 12, 32 at 19).
- **Every configuration has e2 ≥ 1**, and every one has at least one co-edged pair (x_i, p or q). Degrees d_i are at
  most 3. So the five points are always densely co-edged, and surgeries are often blocked by linearity.
- e2 ≥ 2 (162 of 240): always μ = 2 and no G3. e2 = 1 (78): G3 holds in 67, and μ = 3 in 27 of those.
- All 32 configurations at 19 points have one shape: e2 = 2, d = (1, 2, 2), three points of M′ in no minimum
  transversal of M′, two of them p and q. The edges at the x's are x1x2p, x1x3b and x3qv (up to names; checked
  directly on the 32), and Lemma T3 puts {p, q, v} in a tight set S of M′. Then S + x3 is tight. Reaching x1 and x2 needs b ∈ S, which T3
  does not give.
- Lemma T3 on the data: at 12 and 19 points, every triple it covers has a co-edged pair (60) or lies in a tight set
  (87). At 10 points (the block remnants) all 13 such triples are blocked by F₇ instead. So the F₇ exit is real, and
  it is how the blocks escape.
- Lemma MERGE3 applies to 11 configurations (all at 12 points). In each, τ(W) = τ, and W fails linearity (5) or
  sparsity (6).

**13.6 Where this leaves HT5″.**
- No single surgery covers all shapes. A gadget on M′ with at most two new points can copy one shared edge
  x_i x_j a (as {y, z, a}) but not two, so e2 ≥ 2 needs a base that keeps one of the x's.
- The smallest concrete target is the 19-point shape: M has edges x1x2p, x1x3b, x3qv with d = (2, 1, 2); show that b
  lies in a tight set with two points of S + x3.
- The 12-point tight set is the smallest tight set through the five points in every example, and 87 classes of 12-point
  webs occur. So a proof that rebuilds the tight set edge by edge is unlikely; the union rule 13.1 applied to a few
  blocked surgeries is the plausible shape of a proof.

**13.7 Lemma LC (leaf and centre; added after the first draft).** Suppose x1 has exactly the two edges x1x2a and
x1x3b in M, and x2 has only the edge x1x2a (the 19-point shape, with a = p). Put N = M − {x1, x2}. Then
s(N) = 2, and N with a and b merged is not in Q: a and b share an edge, or have a common neighbour in N, or lie in a
tight set of M, or the merge creates F₇ or Q8. If a ∈ {p, q}, the same holds for the pair a, x3.
- *Proof.* A minimum transversal of M through x1 and not x2 exists (a good one through x1), and R + x1 covers M for
  every transversal R of N, so τ(N) = τ − 1 and s(N) = 1 − 6 − 2 + 9 = 2. A transversal R of N of size τ − 1 through
  a and b covers both removed edges, so it is a transversal of M of size τ − 1; so a and b lie in no common minimum
  transversal of N. Merging them keeps τ and gives slack 2 − 3 = −1. For a ∈ {p, q} and x3: R + x1 would be a good
  minimum transversal of M through x1 and x3. ∎
- Data (the 32 configurations at 19 points, scratch check, not in the script): the only pairs among p, q, v, b, x3 in
  no common minimum transversal of N are (p, b) and (p, x3), plus co-edged pairs; and p, b **share an edge of M in
  all 32**, as do b and one of q, v. So here the lemma is met by linearity, and the link from b to the tight set S of
  13.5 runs through edges {p, b, w} and {b, q or v, w′}, which bring new points w, w′ into play. This is the
  "edge by edge" growth that 13.6 warns about.

**13.8 Patches in all slack-1 webs, and the private-edge form of a patch (757-73; hand argument plus data,
unaudited).** A cheap patch (13.2) is a pair (Y, I): I ⊆ Y, Y ≠ V(M), I meets every edge that meets Y, and
9|I| ≤ 3|Y| + e(Y), where e(Y) counts the edges meeting Y. Call it *trivial* if M − Y is a single edge.
- **Lemma PRIV (patches come from part of a minimum transversal).** Let T be a minimum transversal of M and
  J ⊂ T, J ≠ ∅, T; put I = T ∖ J. Let Z be the set of points on edges missed by I, and Y = V(M) ∖ Z. Then
  (i) I ⊆ Y and I meets every edge that meets Y; (ii) the edges inside Z are exactly the edges missed by I, and
  τ(Z) = |J|; (iii) s(M) = s(Z) + 3|Y| + e(Y) − 9|I|. So (Y, I) is a cheap patch exactly when s(Z) ≤ s(M).
  - *Proof.* A point of I lies only on edges met by I, so it is not in Z; an edge missed by I lies inside Z, so an
    edge meeting Y is met by I. This is (i). An edge inside Z has no point of I (those are in Y), which is the
    first half of (ii). J covers the edges missed by I, so τ(Z) ≤ |J|; a transversal of Z together with I covers
    M, so τ(Z) ≥ τ − |I| = |J|. For (iii), points split as |Z| + |Y|, edges as e(Z) + e(Y) by (i) and (ii), and
    τ = |J| + |I|. ∎
  - For J = {t}: Z is the union of the j edges private to t in T (the edges that T meets only in t). They pairwise
    meet only in t, so |Z| = 2j + 1 and s(Z) = 3(2j + 1) + j − 9 = 7j − 6. So a slack-1 web has a trivial patch
    as soon as some minimum transversal has a point with exactly one private edge.
- **Data: every slack-1 Q8-free class we hold has a cheap patch** (`atom3_slack1_patch.py`, logs
  `results/atom3_slack1_patch.log`, 1 s, and `results/atom3_slack1_patch_21.log`, 4 parts of about 22 s). The
  search is over all I up to size τ − 1, smallest first; the table gives the least patch as (|Y|, e(Y), |I|).

  | cell (points, edges, τ) | classes | least cheap patch | what is left |
  |---|---|---|---|
  | (10,7,4) | 5 | (7,6,3), trivial only | one edge |
  | (12,10,5) | 185 | (9,9,4), trivial only | one edge |
  | (12,10,5) | 34 | (2,3,1) | a (10,7,4) web |
  | (17,13,7) | 10 | (7,6,3) | a (10,7,4) web |
  | (19,16,8) | 902 | (7,6,3) | a (12,10,5) web |
  | (21,19,9) | 25,587 | (4,6,2), (7,7,3), (9,9,4) or (11,12,5): 3,195 / 632 / 21,315 / 445 | 17, 14, 12 or 10 points |
  | (21,19,9) | 2 | (18,18,8), trivial only | one edge |

  The first five rows are all 1,136 slack-1 Q8-free classes of the near-tight catalogue. The (21,19,9) rows are the
  25,589 Q8-free classes of the cell file used in 13.2 (9,242 further classes there contain Q8). "Trivial only"
  means no cheap patch with smaller I exists; a patch with |I| = τ − 1 leaves a single edge: with Z = M − Y, the identity in 13.2
  gives s(Z) ≤ s(M) − 9(τ(Z) + |I| − τ), and s(Z) ≥ 0 by T\* on the smaller web Z, so τ(Z) = 1 and
  7j − 6 ≤ 1 forces j = 1. The same step shows that for s(M) ≤ 8 every cheap patch has τ(Z) = τ − |I|, so it is a
  patch of Lemma PRIV.
- **The two 21-point classes with only the trivial patch** are listed in `atom3_slack1_patch.py`. Both have degree
  sequence 2⁸3¹¹4², 1,206 minimum transversals, every point in one, no F₇, and **no HT5 configuration** (scratch
  check with the test of `tournament/critic-work/patch21.py`). So "slack 1 and more than 12 points forces a
  non-trivial patch" is false in general at 21 points, but no HT5 web is among the exceptions.
- **Data at 19 points** (`atom3_rest19.py`, log `results/atom3_rest19.log`, 1 min): each of the 902 classes of
  (19,16,8) contains exactly one 12-point set K with 10 edges inside and τ(K) = 5, and in every class the
  other 7 points cover all edges meeting them with 3 of their own points. So at 19 points every tight slack-1
  12-set is the kernel of a cheap patch.
- **What this says about HT5″.** In all data the five points lie in a kernel of at most 12 points (10 or 12 at 10
  and 12 points; 12 at 19 and 21 points, 13.2), and the kernel is the tight set HT5″ asks for. By Lemma PRIV,
  PATCH-HT5 is the statement: some minimum transversal T has a proper part J whose private edges span a set containing
  the five points with slack at most 1. The case a proof still has to exclude is a tight slack-1 set K through the
  five whose rest R = M − K cannot cover the edges meeting it with τ(M) − τ(K) of its own points (it needs a point
  of K to do so; by the identity in 13.2, 3|R| + e(R) = 9(τ(M) − τ(K)) holds either way). This does not occur at 19
  points (previous bullet). We have no argument that it cannot occur at 25 points or more. **HT5″ stays open.**
