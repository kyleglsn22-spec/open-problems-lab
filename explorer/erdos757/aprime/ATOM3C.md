# ATOM3C: the EDGE3 hub-degree-0 residues (notes 757-62)

Owner: hard-core thread (handed over by the A′ proof thread on 2026-12-02). Setting and notation from `ATOM3.md` §9(b)
and §12. §§1–3 (757-62) passed the in-house audit (PR 4207); §§4–5 (757-63) are **unaudited**. Q = the Q8-free members of C
(no realisability filter). They use T\* below n, F3, Lemmas 8, 9 and 14 and Theorem 10 (`README.md`), and the atom's
lack of leaves and of 1- and 2-edge cuts.

## 0. Setting

H is a smallest T\* counterexample, an atom, n ≥ 29, s(H) = 0. g = k1k2k3 is an edge of three degree-2 points, the
pencil edges are {k_i, y, x_i}, and deg_B(y) = 0 where B = H − {k1, k2, k3}. Put M = B − y (slack 2). The x's
pairwise lie in no common minimum transversal of M, each lies in one, and x1x2x3 is not an edge.
d_i = deg_M(x_i) ≥ 1, e2 = the number of x-pairs sharing an edge (e2 ≤ 1, `ATOM3.md` §9(b)),
M′ = M − {x1, x2, x3}, Δ = τ(M) − τ(M′). The edges of H not in M′ are g, the pencil, and the M-edges at the x's.

Call a pair of points P of M′ *unmeetable* if no minimum transversal of M′ meets P. Both its points are then forced.

## 1. Residue (i), e2 = 1: a third unmeetable pair, and M′ is connected (757-62)

From `ATOM3.md` §9(b): the edges at the x's in M are x1x2a, x1u1v1, x2u2v2 and x3cc′. Here Δ = 2 and s(M′) = 7, and
P1 = {u1, v1} and P2 = {u2, v2} are unmeetable.

**Lemma C1.** P3 = {c, c′} is also unmeetable. The three pairs are distinct, and no pair lies in an edge of M′.
*Proof.* Suppose a minimum transversal T0 of M′ meets P3. Then T0 ∪ {x1, x2} covers M:
- x1x2a, x1u1v1 and x2u2v2 are covered by x1 or x2;
- x3cc′ is covered by T0.

It has τ(M′) + 2 = τ(M) points and contains x1 and x2, against the hypothesis on the x's. Each pair lies in an edge at
an x, so linearity makes the pairs distinct and keeps them out of every edge of M′. ∎

**Lemma C2 (M′ is connected and sits at the F+ bound).** M′ is connected, s(M′) = 7, and M′ has at least three
forced points (those of P1 ∪ P2 ∪ P3).
*Proof.*
1. P1 ≠ P2 gives at least three distinct forced points.
2. **All forced points lie in one component.** By Lemma 8, a component with one forced vertex v has slack
   ≥ 3 + d(v) + nb ≥ 4, unless it is the single vertex v. A component with two or more forced vertices has slack ≥ 5.
   An isolated point of M′ is forced and its component has slack 3. (It need not be a leaf of H: a point can lie on
   two x-edges, which linearity allows.) With at least three forced points, any split over two or more components
   costs at least min(3 + 5, 3 + 3 + 3, 4 + 5) = 8 > 7 = s(M′).
3. Let M′₀ be that component. It is connected, in Q, smaller than H, and has ≥ 3 forced points. Theorem 10 gives
   s(M′₀) ≥ 6, and F3 excludes 6, so s(M′₀) = 7. Every other component therefore has slack 0, so it is a block.
4. **No other component.** Let X be another component (a block). Its points are not forced, so X contains no point of
   P1, P2 or P3. The only H-edges outside M′ that can meet X are the x-edges, and of those only x1x2a (through a) can
   meet X. So X is joined to the rest of H by at most one edge, which is a 1-edge cut (or H is disconnected). ∎

**Lemma C3 (two pendants).** For any two of the three pairs, say P_i and P_j, some transversal of M′ with
τ(M′) + 1 points meets both.
*Proof.* Put N = M′ + P_i z_i + P_j z_j with new points z_i, z_j.
- N ∈ Q. It is linear because the pairs lie in no edge of M′ and are distinct. It is sparse because each new point
  brings one edge. It has no F₇ or Q8 copy through a point of degree 1.
- N has n − 5 < n points, and its component containing z_i is not a block (z_i is a leaf). So T\* gives s(N) ≥ 1.
- s(N) = 7 + 8 − 9(τ(N) − τ(M′)) (two new points and two new edges add 8), so τ(N) = τ(M′) + 1.
- A transversal T of N with τ(M′) + 1 points avoids both z's. If it contained both, T minus them would cover M′ with
  τ(M′) − 1 points. If it contained only z_i, then T − z_i would be a minimum transversal of M′ meeting P_j.
- So T ⊆ V(M′), and T meets P_i and P_j. ∎

**Reading.** Residue (i) is exactly an **equality case of F+ at k ≥ 3**: a connected member of Q at slack 7 with
three unmeetable, pairwise distinct, non-co-edged pairs, where any two pairs can be met by one extra point. This is
the same open statement as Lemma E4 of `ATOM3.md` §8 (Conjecture B at equality, slack 7), now with pairs in place of
single forced points. What closes both is an equality characterisation of F+ (k ≥ 3), for example "slack 7 with three
forced points only on at most 21 points". The known equality examples are the 7-point trees.

## 2. Residue (ii), e2 = 0: reduction by the degree vector (757-62)

From `ATOM3.md` §9(b): every d_l ≤ 2, Δ = 2 and s(M′) = 11 − Σd. If d_l = 1, the pair Q_l of x_l's edge is
unmeetable. If d_l = 2, with pairs Q_l1 and Q_l2, no minimum transversal of M′ meets both. Distinct x-edges give
distinct pairs (linearity), and no pair lies in an edge of M′. Write d sorted decreasingly.

The component argument of Lemma C2 applies whenever there are at least three distinct forced points: by Lemma 8,
splitting them costs at least min(3 + 5, 3 + 3 + 3, 4 + 5) = 8. An isolated point of M′ is forced with slack 3; it can
lie on two x-edges, so it need not be a leaf of H. Where the bound is 8 the isolated case is handled separately below.

- **d = (1, 1, 1), s(M′) = 8.** Three unmeetable pairs give ≥ 3 distinct forced points, all in one component M′₀.
  - **No forced point is isolated.** Suppose p is isolated in M′. Every x-edge pair is forced, so p lies on two x-edges,
    say with Q1 = {p, q1} and Q2 = {p, q2}, and q1 ≠ q2 by linearity. The rest R of M′ has slack ≤ 8 − 3 = 5 and
    contains q1 and q2. If q1 and q2 lie in different components of R, the cost is ≥ 3 + 3 = 6 > 5. If Q3 = {q1, q2},
    then q1 and q2 are forced and not co-edged in one component, and Lemma 9 gives ≥ 6 > 5. Otherwise Q3 brings a
    third forced point of R (it cannot contain p together with q1 or q2, by linearity), and Theorem 10 or splitting
    gives ≥ 6 > 5. So no point is isolated, and the forced points all lie in one component M′₀.
  - Theorem 10 and F3 give s(M′₀) ≥ 7, so every other component has slack ≤ 1 and contains no forced point.
  - Such a component meets no x-edge, because every x-edge's pair is forced and so lies in M′₀. Then H would be
    disconnected. So **M′ is connected at slack 8 with three unmeetable pairs**.
  - The two-pendant argument of Lemma C3 gives s(N) = 8 + 8 − 9(τ(N) − τ(M′)) ≥ 1. So again any two pairs are met
    by some transversal with τ(M′) + 1 points.
  - Here M itself is M′ plus three pendant edges (each x is a leaf of M).
- **d = (2, 1, 1), s(M′) = 7.** Q2 and Q3 are unmeetable, giving ≥ 3 distinct forced points. As in Lemma C2,
  s(M′₀) = 7 and the other components are blocks with no forced point.
  - Such a block can meet only x1's two edges, which would be a ≤ 2-edge cut.
  - So **M′ is connected at the F+ bound** (slack 7, ≥ 3 forced points): the same statement as residue (i).
- **d = (2, 2, 1), s(M′) = 6.** Q3 is unmeetable. Its two points c and c′ are forced and not co-edged.
  - **They are not both isolated.** If they were, the rest of M′ has slack 6 − 3 − 3 = 0, so it is a union of blocks.
    In a union of blocks every point lies in a minimum transversal, and by Fact P (and independence across blocks)
    any two points lie in a common one. So a pair meets a minimum transversal of M′ iff it contains a block point, and
    two such pairs are met together. Hence for each of x1 and x2 one of its two pairs has no block point, so that pair
    is {c, c′} = Q3. That contradicts the distinctness of the pairs (linearity).
  - They lie in one component: one isolated plus one elsewhere costs ≥ 3 + 4 = 7 > 6, and two non-isolated
    components cost ≥ 4 + 4 = 8.
  - Lemma 9 on that component gives slack ≥ 6, so it has slack exactly 6 and the other components are blocks.
  - **This is Lemma 9 at equality.** Lemma 9 is sharp on small webs, so this case needs extra input: the x1/x2
    bundles, or the cut structure, since the blocks can meet up to four x-edges.
- **d = (2, 2, 2), s(M′) = 5.** No unmeetable pair is known. Each x has two pairs that no minimum transversal meets
  together. Not reduced here.

## 3. Where the residues stand

| residue | M′ | reduces to |
|---|---|---|
| (i) e2 = 1, d = (2,2,1) | connected, s = 7, 3 unmeetable pairs | F+ (k ≥ 3) equality |
| (ii) d = (2,1,1) | connected, s = 7, 2 unmeetable pairs | F+ (k ≥ 3) equality |
| (ii) d = (1,1,1) | connected, s = 8, 3 unmeetable pairs | open (one above the F+ bound) |
| (ii) d = (2,2,1) | one component at s = 6 plus blocks | Lemma 9 equality |
| (ii) d = (2,2,2) | s = 5 | open |

Two of the five cases are F+ (k ≥ 3) equality statements. §4 below shows that the s(H) = −1 star case of §8 needs no
such statement (it is vacuous), and §5 shows that "equality only on small webs" is false, so these residues need the
x-edge structure, not size. Data (`ATOM3.md` §12): there is no e2 = 0 triple up to 17 points, and the only e2 = 1 triple extends to
block S1.

## 4. Lemma E4 of `ATOM3.md` §8 is vacuous: the star case at s(H) = −1 cannot occur (757-63, hand argument)

**Lemma C4.** In the setting of `ATOM3.md` §8 with s(B) = 4, the configuration of Lemma E4 does not exist.

*Proof.* Steps 1–4 of E4's proof give deg_B(y) = 0, M = B − y with s(M) = 1, x's pairwise in no common minimum
transversal of M, the triangle edges x1x2a, x1x3b, x2x3c, and d = (2, 2, 2). So the edges of M are those of
M′ = M − {x1, x2, x3} plus the three triangle edges, and nothing else.
- Let T0 be any minimum transversal of M′. Then T0 ∪ {x1, x2} covers all three triangle edges, so it is a transversal
  of M with τ(M′) + 2 points through two x's.
- Two x's lie in no common minimum transversal of M, so τ(M) < τ(M′) + 2, i.e. Δ = τ(M) − τ(M′) ≤ 1.
- Then s(M′) = s(M) − 9 − 3 + 9Δ ≤ 1 − 12 + 9 = −2. M′ is in Q (a sub-web of H) and has n − 7 points, so T\* gives
  s(M′) ≥ 0. Contradiction. ∎

The slip in E4 was step 5, which allowed Δ = 2. Step 4's own remark that deleting two x's drops τ by exactly 1 already
says Δ = 1. **So the s(H) = −1 star leftover of §§5–8 is closed, conditional only on what steps 1–4 of E4 use** (F3,
T\* below n, Fact P, Lemmas 8, 11, 12, Theorem 10). It no longer needs Conjecture B at equality.

## 5. Slack 7 with three forced points is not confined to small webs (757-63, data)

`atom3c_eq7.py` lists every connected member L of Q with s(L) = 7 and k ≥ 3 forced points, by full enumeration
(`forced_vertices.py`'s generator) up to 11 points (log `results/atom3c_eq7_11.log`), later to 12 points
(`results/atom3c_eq7_12.log`, about 40 minutes), and adds the 27-point witness
of the `f3_hunt.py` run (`README.md`, data list). Data only, unaudited.
- **Up to 11 points: 14 classes,** 2 on 7 points (the two 7-point trees) and 12 on 9 points (7 edges each, the
  sparsity maximum n − 2, τ = 3). No class on 8, 10 or 11 points; that is forced by arithmetic, since 3n + m ≡ 7
  (mod 9) with (n − 1)/2 ≤ m ≤ n − 2 has no solution there. The next possible sizes are 12 (m = 7), 14, 15 and 16.
- **12 points: none.** The 12-point run finds the same 14 classes and no new one, so the first size still open
  between 9 and 27 is 14.
- **The 27-point witness** has m = 25, τ = 11, s = 7 and forced points 1, 24, 26.
- **Every one of them passes every local test we have.** Each forced triple is blocked (two of its points share an
  edge, or L + abc ∉ Q), so it meets Conjecture B's hypothesis and E4's "moreover" clause. For each triple the full
  7-point triangle gadget of `ATOM3.md` §8 can be attached keeping the result in Q. And every two forced points lie in
  a transversal with τ(L) + 1 points (the conclusion of Lemma C3).

**Consequence.** Statements like "a connected member of Q with three forced points at slack 7 has at most 21 points"
are **false** (the 27-point witness). Earlier wording that the equality cases of Conjecture B are the 7-point trees
was also wrong: ten of the twelve 9-point classes are equality cases (the other two have every forced triple
adjacent, so they fall outside Conjecture B's non-adjacent hypothesis, but all twelve are equality cases of F+ at
k ≥ 3 and fit E4's "moreover"). Residue (i) and the (2,1,1) case (§§1–2) therefore cannot be
closed by size. What they have beyond these webs is the x-edge structure: unmeetable **pairs** rather than forced
points, the pairs' x-edges, and the atom's cut conditions. Those are the next things to use.

## 6. The (2,2,2) case: first reductions (757-64, hand argument, unaudited)

Setting of §2 with d = (2, 2, 2), so s(M′) = 5. Each x_l has two pairs Q_l1, Q_l2, and no minimum transversal of M′
meets both pairs of the same x.

**Lemma C5.**
1. **No pair is unmeetable.** An unmeetable pair is two forced points that share no edge of M′. In one component,
   Lemma 9 gives slack ≥ 6 > 5. In two components, the cost is ≥ 3 + 3 > 5.
2. **Each x's side costs at least 4.** Let U_l be the union of the components of M′ that meet Q_l1 ∪ Q_l2, and
   W_l = U_l + x_l, the sub-web of H induced on V(U_l) ∪ {x_l}. W_l is connected, in Q, and has fewer than n points.
   - τ(W_l) = τ(U_l) + 1. A transversal with τ(U_l) points avoiding x_l would be a minimum transversal of U_l meeting
     both pairs, and it would extend to a minimum transversal of M′ meeting both.
   - So s(W_l) = s(U_l) + 3 + 2 − 9 = s(U_l) − 4. T\* gives s(U_l) ≥ 4, with equality only if W_l is a block.
   - Hence any two of U_1, U_2, U_3 share a component, since otherwise s(M′) ≥ 8.
3. **Any two x's, but not all three.** M′ + x_i + x_j has slack 5 + 10 − 9Δ_ij ≥ 0, so Δ_ij ≤ 1. A transversal of
   that size cannot contain an x (as in Lemma C1), so **some transversal of M′ with τ(M′) + 1 points meets all four
   pairs of x_i and x_j**. Since Δ = 2 for M, **no such transversal meets all six pairs**.
4. **Connection.** The pencils and g avoid M′, so every component of M′ meets some pair, i.e. M′ = U_1 ∪ U_2 ∪ U_3.
   A block component of M′ meets at least three x-edges, else it hangs on a 1- or 2-edge cut.

**Reading.** (2,2,2) is now "a slack-5 web, no unmeetable pair, three x's whose pairs are met two x's at a time by
an excess-1 transversal but never all three". When some s(U_l) = 4, W_l is one of the nine 14-point blocks with
x_l a degree-2 point, and the case becomes a finite check on the blocks plus a slack-1 remainder. When all
s(U_l) = 5, the U_l are all of M′ up to blocks. Neither sub-case is closed here.

**Lemma C6 (shape of M′ in the (2,2,2) case; hand argument, unaudited).** One of the following holds:
- **(α)** M′ is connected, with s(M′) = 5 and at most one forced point;
- **(β)** M′ = C + {f}, where C is connected with s(C) = 2, f is an isolated point of M′, and each x_k has one edge
  {x_k, f, q_k} with q_k ∈ C and its other pair Q_k inside C.

In particular the sub-case "some s(U_l) = 4" (U_l + x_l a 14-point block plus a slack-1 rest) is impossible, with
no census assumption: there M′ = U_l ∪ R is disconnected and has no forced point.

*Proof.*
1. **At most one forced point.** One forced point costs ≥ 3 (≥ 4 unless isolated, Lemma 8). Two forced points cost
   ≥ 6 (Lemma 9, which allows disconnected webs, or Lemma 14 if they share an edge). s(M′) = 5.
2. **The basic step.** Minimum transversals of M′ are unions of minimum transversals of its components, and a point
   that is not forced lies in one. So if a ∈ Q_k1 and b ∈ Q_k2 are both non-forced and lie in different components,
   some minimum transversal meets both pairs of x_k, against the d_k = 2 condition. Hence, for each k, all non-forced
   points of Q_k1 ∪ Q_k2 lie in one component C_k.
3. **If x_k's pairs avoid every forced point,** then U_k = C_k and s(C_k) ≥ 4 by Lemma C5.
4. **If one pair is {f, q_k} with f forced, f ∉ C_k,** take the sub-web induced on V(C_k) ∪ {x_k, f}. Its edges are
   those of C_k, x_k ∪ Q_k and {x_k, q_k, f}, so f is a leaf. A transversal with τ(C_k) points would avoid x_k and f
   and be a minimum transversal of C_k containing q_k and meeting Q_k, which extends to one of M′ meeting both pairs.
   So τ rises by 1 and its slack is s(C_k) + 6 + 2 − 9 = s(C_k) − 1. It is connected and has a leaf, so T\* gives
   ≥ 1, and s(C_k) ≥ 2.
5. **No forced point.** Each U_k = C_k has slack ≥ 4, so all C_k are one component C (else ≥ 8). A component meeting
   no pair meets no edge outside M′ (the pencils and g avoid M′), so H would be disconnected. So M′ = C: case (α).
6. **One forced point f, in a component D.**
   - If D = {f}, the other components have slack ≤ 2. By 3, f lies in a pair of every x_k. By 4, each s(C_k) ≥ 2, so
     all C_k are one component C with s(C) = 2. As in 5, M′ = C + {f}: case (β).
   - If D is not a single point, s(D) ≥ 4, and the other components have slack ≤ 1. By 3 and 4, every C_k ≠ D would
     need slack ≥ 4 or ≥ 2. So every C_k = D, and as in 5, M′ = D: case (α).
7. **The block sub-case.** If s(U_l) = 4, then U_l = X − x_l for a block X, and every point of U_l lies in a minimum
   transversal of U_l (Fact P on X: x_l and the point lie in a common minimum transversal of X; remove x_l). The rest
   R = M′ − U_l has slack 1, so it has no forced point either, and it is non-empty because n ≥ 29 > 20. So M′ has no
   forced point and is disconnected, against 5. ∎

**Reading.** (2,2,2) is down to two connected shapes. (β) is the sharper one: in H, f has degree 3 (one x-edge per
x), and a transversal C-min ∪ {f, y, k} would have τ(H) − 1 points, so **no minimum transversal of C meets all three
Q_k**, while for each k none contains q_k and meets Q_k. n ≥ 29 gives |C| ≥ 21. Neither (α) nor (β) is closed here.
Data (`atom3c_blockpairs.py`, log `results/atom3c_blockpairs.log`, all 72 degree-2 block points): inside a block minus
a degree-2 point there are only one or two disjoint pair-pairs that no minimum transversal meets together.

## 7. Gadget swaps do not shrink the residues (757-64, data)

A smallest counterexample H can sometimes be shrunk by replacing a piece with a smaller piece that raises τ just as
much. `atom3c_gadget.py` (log `results/atom3c_gadget.log`) tests this for the two gadgets here. Data only.
- **Residue (i).** The 7-point gadget (x's, y, k's; 8 edges, slack 29) costs 4, 3 or 2 extra points, according to
  whether a transversal of M′ meets no pair, some pair, or a and all three pairs. No linear gadget on at most 6 new
  points, built from new triples, P_i plus a new point, and a plus two new points, with slack ≤ 29, does as well.
- **Pencil part, all residues.** y, k1, k2, k3 with the pencils and g (slack 16) cost 2 when at most one x is chosen
  and 1 otherwise. No gadget on at most 3 new points over x1, x2, x3 with slack ≤ 16 does as well.
- The audit re-ran the residue (i) search for p = 1, …, 6 without requiring every pair to be used: still no hit.
- Gadgets that use single points of a pair, or other points of M′, were not searched.
- Q-membership was ignored, so these are clean negatives within the searched families. The residues are T\* itself at the gadget, not a local
  replacement lemma.

## 8. Exclusive pairs at slack 2: toward PPE2 (757-66, hand arguments, unaudited)

Shape (β) of Lemma C6 asks, for each k, that no minimum transversal of C (connected, slack 2) holds q_k together with
a point of Q_k. Call two points **exclusive** if no minimum transversal holds both. The idea seat's data (17-point
near-tight slack-2 classes, notes outside the repo) suggests **PPE2**: if q is exclusive with both points of a pair
{u, v} that shares no edge, then q is a leaf whose edge passes through u or v. Two steps toward it:

**Lemma C7 (Lemma 11 at slack 2).** Let C ∈ Q be connected with s(C) = 2, with T\* below n(C), and let p, q be exclusive.
1. If p and q share no edge, then d(p) + d(q) ≤ 4.
2. If they share an edge pqr, then d(p) + d(q) ≤ 5.

*Proof.* C has no forced point (Lemma 8), so τ(C − p) = τ − 1. Exclusivity gives τ(C − p − q) ≥ τ − 1, so equality.
1. s(C − p − q) = 2 − 6 − d(p) − d(q) + 9 = 5 − d(p) − d(q) ≥ 0. If the sum is 5, C − p − q has slack 0, so it is a
   union of k blocks (an isolated point has slack 3). Route the five link pairs of p and q to blocks they meet, at most
   two per block (a pair meeting only one block lies inside it, since C − p − q is all blocks). A block plus p, q has 16 points and so at most 14 edges, which leaves room for at most two link pairs
   inside it. Two blocks plus p, q have 30 points and at most 28 edges, so at most four link pairs lie inside their
   union. With five pairs in all, Hall's condition holds for every set of pairs. Fact P then gives a minimum
   transversal of each block through its assigned points, and their union covers C with 6k = τ − 1 points.
2. Now s(C − p − q) = 2 − 6 − (d(p) + d(q) − 1) + 9 = 6 − d(p) − d(q). If the sum is 6, route the four link pairs and
   the single point r in the same way (each counts as an edge inside a block plus p, q). ∎

**Lemma C8 (merging exclusive points).** Let C ∈ Q be connected, and let p, q be exclusive points that share no edge
and have no common neighbour. Let C′ be C with p and q identified into one point w. Then τ(C′) ≥ τ(C), so
s(C′) ≤ s(C) − 3.
*Proof.* A transversal of C′ through w is T ∪ {w} with T covering C − p − q, so it has ≥ τ(C − p − q) + 1 ≥ τ points
(exclusivity). One avoiding w is a transversal of C avoiding p and q. ∎

So if s(C) ≤ 2, then C′ ∉ Q (T\* would give s(C′) ≥ 0). C′ is connected and linear, so the obstruction is sparsity
(equivalently, p and q lie in a common tight set of C, since e_C[S − w + p + q] = e_{C′}[S]), or an F₇, or a Q8. At
slack 2, every exclusive pair is therefore co-edged, has a common neighbour, lies in a tight set, or merges into an F₇
or a Q8. In the idea seat's 120 cases at 17 points (notes outside the repo, unverified here), the merge of the leaf q into v is always blocked by sparsity, with
u, v, w in a tight set of C − q.

**Update (757-67): PPE2 is false.** Take a slack-7 web L with four forced points a, b, u, v, where neither {a, b}
nor {u, v} lies in an edge, and add a leaf edge {a, b, q}. Then C = L + abq is in Q, connected, with slack 2, and q
is exclusive with u and with v, but q's edge avoids both. `atom3c_ppe2.py` (log `results/atom3c_ppe2.log`) finds 12
such C on 10 points, built from the 9-point classes of §5. For example, L = 012, 034, 057, 148, 245, 356, 678 with
forced points 1, 2, 3, 7, and the leaf on {1, 3}. Data, unaudited.

**Lemma C9 (what does hold).** In a connected slack-2 member C of Q, let q be exclusive with u and with v, where
u and v share no edge. Then d(q) ≤ 2. If d(q) = 2, C − q is at Lemma 9 equality (slack 6) with exactly u and v
forced ("exactly" uses F3). If q is a leaf with edge qab, C − q has slack 7, with a, b, u and v forced.
*Proof.* q is not forced (Lemma 8), so τ(C − q) = τ − 1. The minimum transversals of C − q are exactly T − q for the
minimum transversals T of C through q, which miss u and v. So u and v are forced in C − q. Lemma 9 gives
s(C − q) = 2 − 3 − d(q) + 9 = 8 − d(q) ≥ 6. At d(q) = 2, a third forced point would cost ≥ 7 (Theorem 10 and F3 in one
component; Lemma 9 plus Lemma 8 across components). For a leaf, a or b in a minimum transversal of C − q would give a
transversal of C with τ − 1 points. ∎

So for shape (β) the three points q_k have degree ≤ 2, and each C − q_k is either a Lemma 9 equality web or (for a
leaf) a slack-7 web with three or four forced points, the class that §5 shows is not small.

## 9. Shape (α): no example up to 12 points (757-68, data)

Shape (α) of Lemma C6: M′ connected, s(M′) = 5, and each x_l meets M′ in two edges {x_l} ∪ P_l and {x_l} ∪ Q_l,
where P_l and Q_l are disjoint pairs not inside an edge of M′ and the six pairs are distinct (linearity).
`atom3c_alpha.py` takes every connected slack-5 class from `forced_vertices.py`'s generator up to 12 points
(6 classes on 9 points, 566 on 11, none on 10 or 12) and every choice of the three pair-pairs that passes the
necessary conditions of §6:

- no minimum transversal of M′ meets both P_l and Q_l (for each l);
- for each two x's, some transversal of M′ with τ(M′) + 1 points meets their four pairs, and no minimum one does;
- no transversal with τ(M′) + 1 points meets all six pairs.

It then builds H (pencils k_l y x_l and g = k1k2k3), checks τ(H) = τ(M′) + 4 directly, and tests H for membership in Q.
Log: `results/atom3c_alpha.log` (about 20 seconds once the class list is built; the 12-point class list takes about
an hour with `make_classes_pkl.py 12`).

**Result.** Only one configuration passes the τ conditions (M′ on 11 points: 012, 034, 057, 139, 148, 15a, 29a, 356),
with pairs {4,6}, {7,8} for x1, {4,7}, {6,8} for x2 and {5,8}, {6,7} for x3. Its H fails sparsity: the
ten points 0, 3, 4, 5, 6, 7, 8, x1, x2, x3 carry 9 edges (the six x-edges plus 034, 057, 356). So there is no shape (α) with |M′| ≤ 12, that is |H| ≤ 19.
The binding condition is the last one: 1,730 pairs of pair-pairs pass the pairwise test (67 on 9 points, 1,663 on 11), but only one triangle avoids an
excess-1 transversal meeting all six pairs.

Structural note. K = M′ + x1 + x2 + x3 has slack 5 + 9 + 6 − 18 = 2, the x's are pairwise exclusive in K and share
no edge, so C7 holds with equality (degree sum 4), and by C9 each K − x_l is at Lemma 9 equality with exactly the other
two x's forced. So (α) is the statement that a slack-2 web cannot carry three such points; the data say the only
near miss is blocked by sparsity, as in §8.

Side check (data). The same 12-point class list has 104 connected slack-7 classes on 12 points, 94 with no forced
point and 10 with one. So none has three or more forced points, which matches §5's "12 points: none". This is a second
forced-point computation (brute force over minimum transversals, in `atom3c_alpha.py`, same log), not an independent
enumeration: it uses the same generator as `atom3c_eq7.py`.

## 10. Shape (α): the τ conditions, two merge lemmas, and the rotating triangle (757-70, hand arguments, unaudited)

Notation as in §9: t = τ(M′), and x_l meets M′ in the pairs P_l, Q_l. K = M′ + x1 + x2 + x3 (a sub-web of H, so in Q,
connected), s(K) = 2 when τ(K) = t + 2.

**Exact τ condition.** τ(H) = t + 4 if and only if
(a) no minimum transversal of M′ meets both pairs of one x, and
(c) no transversal of M′ with t + 1 points meets all six pairs.
*Proof.* A cover of H either uses y (cost 2 with one k for g, plus a transversal T of M′ with t + e points, plus one x for
each x whose two pairs T does not both meet: total t + e + 5 − h(T), where h(T) counts the x's T double-meets), or it
avoids y (then each pencil needs x_l or k_l, total ≥ 3 + t + e, and = 3 + t + e when h(T) ≥ 1, since a k_l then also
covers g). So τ(H) = t + 4 iff h(T) ≤ 1 + e for all T and e = 0 forces h(T) = 0, i.e. (a) and (c) (for e ≥ 2,
h ≤ 3 is automatic). ∎
Given (a), (c) says τ(K) ≥ t + 2, and T\* makes it equality (else s(K) = −7), so s(K) = 2. The pairwise condition (b) of §9 (for each two x's some T with t + 1
points meets their four pairs) follows from T\* on M′ + x_i + x_j.

**Lemma C10 (MERGE-X).** For any two x's, x_m and x_n, one of: (L) a pair of x_m and a pair of x_n share a point
(x_m, x_n have a common neighbour); (S) x_m, x_n lie in a common tight set of K; (F) identifying x_m with x_n creates
an F₇ or a Q8.
*Proof.* x_m, x_n are exclusive in K: a minimum transversal of K through both has t further points covering M′ and both
pairs of the third x, against (a). They share no edge. Lemma C8 then gives τ(K′) ≥ τ(K) for the merged web K′, so
s(K′) ≤ −1 and K′ ∉ Q (T\*); K′ is connected, so the failure is linearity (a common neighbour), sparsity, an F₇ or a Q8. ∎

**Lemma C11 (MERGE-V).** Suppose (L) holds for all three pairs, with shared points v12, v13, v23, distinct, such that
every one of the six pairs contains some v, and for each two v's some x has them in different pairs. Let M″ be M′ with
v12, v13, v23 identified into one point w. Then τ(M″) ≥ t, so s(M″) ≤ −1 and M″ ∉ Q: two v's share an edge or a
neighbour in M′, or lie in a common tight set, or the merge creates an F₇ or a Q8.
*Proof.* The v's are pairwise exclusive in M′ (a minimum transversal through two of them would meet both pairs of the x
that separates them, against (a)). A cover of M″ avoiding w is a transversal of M′ (≥ t points). One through w is
w plus a cover R of M′ − {v's}; if |R| ≤ t − 2, then R + {v12, v13, v23} is a transversal of M′ with ≤ t + 1 points
that meets all six pairs, against (c) (with fewer points, against (a)). So |R| ≥ t − 1. ∎

**Data (7 configurations of §9 and PR 4463, the only ones passing (a) and (c) up to 17 points).**
- All 7 are a *rotating triangle*: three points u0, u1, u2 of M′ with x_l's first pair = {u0, u1, u2} − u_l and
  x_l's second pair {u_l, a_l}. Then v_mn are the u's and the hypotheses of C11 hold.
- In all 7, C11's merge is blocked by linearity: two u's have a common neighbour in M′, and in all 7 it is the a-point
  of the third x. In 5 of the 7 the three a-points are distinct, so the pattern is a clean F₇-minus-a-line centred at
  that a-point (as the idea seat noted); in the other 2 (the 11-point case and the first 13-point one) two a-points
  coincide. No two u's share an edge.
- (a) and the pairwise condition do not force the shape, but (a) and (c) do on the small data.
  `atom3c_alpha_shapes.py` (log `results/atom3c_alpha_shapes.log`) on the 9- and 11-point slack-5 classes:
  with (a) and the strong form (b+) of (b) (the (t+1)-transversals meeting the four pairs of two x's cover every point
  of M′), the triangles of x's failing (c) are 177 rotating and 940 not; the only one passing (c) is the known
  rotating 11-point case. The Auditor's count with the plain (b) filter is 189 rotating and 1,066 not (14 + 175 and
  62 + 1,004). With (a) and (c) only (no (b)), the sole surviving triple is again the rotating 11-point case.

Open: show that (a)–(c) force (L) for all three pairs and the rotating triangle (rule out (S), (F) in C10 and the
"hexagon" where each x has its two v's in different pairs), then turn C11's linearity blocking into a sparsity or F₇
contradiction in H.
