# Notes 757-25: negative results for job (a), and positive leftovers (data)

Status: computer checks plus one counting remark. Nothing here is a new lemma for the proof. The point is to record
the routes we tested and that fail, each with its witness and script, so that nobody repeats them. The open core of
job (a) is unchanged: a smallest T* counterexample is an atom (no leaf, no cut vertex, no 1- or 2-edge cut, given F3;
JOBA.md, Theorem CUT) with at least 29 points, plus the leftovers of F3.

Terms. Slack s = 3n + m − 9τ. An *atom* is a leafless member with no bipartition (an edge on each side) crossed by
exactly 1 or 2 edges. A *block* is one of the nine 14-point slack-0 members.

## 1. "T*1" is false: there is a slack-1 atom on 21 points

T*1 was the statement "slack 0 ⇒ block, and every slack-1 atom has at most 12 points" (proposed as a strengthened
induction hypothesis). Witness (n = 21, m = 19, τ = 9, s = 1):

    (0,1,7) (0,8,9) (1,2,3) (2,7,10) (3,7,11) (4,5,6) (4,12,13) (5,9,13) (5,16,18) (6,8,13) (6,16,20)
    (7,9,16) (8,11,12) (9,10,12) (10,11,13) (14,15,16) (14,17,18) (15,18,19) (17,19,20)

It is a block on 0–13 and a 7-point slack-7 piece on 14–20 joined by three edges, each meeting the piece in its forced
points: 0 + 7 + 3 − 9 = 1.

- Library-free check, `joba_k2_verify21.py` (`results/joba_k2_verify21.log`): linear, leafless, brute-force τ = 9,
  sparsity on all 2^21 subsets, and no 1- or 2-edge cut.
- Q8-freeness and F7-freeness use the shared library (`has_q8`, `has_f7`).
- Search: `joba_k2.py` (`results/joba_k2_k3.log`). It glues a piece L of slack ≤ 4 (all up to 12 points, plus the
  blocks) to a piece R (up to 12 points, slack ≤ 8, with forced points), using 3 crossing triples that meet R in
  forced points, with sampled L-parts. It found 510 slack-1 atoms on 21 points.

## 2. "ATOM-GAP" is false: the least slack of atoms does not grow with n

ATOM-GAP was the hope that atoms satisfy a strictly better bound than T*, roughly s ≥ c(n − 14). Least slack of atoms
found: 10 points: 1; 12: 1; 14: 0 (blocks); 17: 2; 19: 2 (21,096 found by `joba_k2.py`, block + 5-point slack-8
piece); 21: 1 (§1). Block + forced piece across a 3-edge cut is a general construction, so atoms are not rare at any
size.

Related data (`joba_k3.py`, `results/joba_k3.log`): of the 3,435 leafless slack-2 atoms at 17 points, 3,410 have a
3-edge cut with sides of slack 1 and 7 (1 + 7 + 3 − 9 = 2). 22 have no 3-edge cut. The other 3 have only cuts of type
(3, 14) with side slacks 1 and 16 and t = 2 (1 + 16 + 3 − 18 = 2).

## 3. Small local replacements never gain structurally

Already in JOBA.md (data section). No move "delete U, add k new edges" with |U| ≤ 2 and k ≤ 2 has structural gain ≥ 0,
on all 1,009 classes tested; none with |U| ≤ 3 on the five no-move classes. Scripts: `joba_r3.py`, `joba_r3s.py`.

The same holds for the gadgets of the EDGE3 hub-degree-0 residues, within the searched families: no gadget on at
most 6 new points built from new triples, P_i plus a new point, and a plus two new points replaces the residue (i)
gadget, and none on at most 3 new points attached only at x1, x2, x3 replaces the pencil part (`ATOM3C.md` §7,
`atom3c_gadget.py`, 757-64). Gadgets using single points of a pair, or other points of M′, were not searched.

## 4. Case P4 needs 7m ≥ 6n, so its absence from the data is no evidence

P4 is the case of a leafless member in which no edge holds two degree-2 points (n2 = number of degree-2 points).

- Counting: 3m = Σ d ≥ 3n − n2, and in P4, 2·n2 ≤ m, so 7m ≥ 6n.
- With sparsity (m ≤ n − 2), P4 needs n ≥ 14. At n = 14 it needs m = 12, with every edge holding exactly one degree-2
  point and every other point of degree 3.
- At 17 points and slack 2, m = 14 < 6·17/7, so P4 is impossible there.
- `joba_p4.py` (`results/joba_p4.log`): none of the leafless connected Q8-free classes up to 12 points (any slack) is
  P4, as counting forces.
- `joba_g1.py` (`results/joba_g1.log`): no near-tight atom (slack ≤ 2) is P4.

All of this is forced by the count. P4 lives only in the dense regime 7m ≥ 6n.

## 5. MIX with weights (3, 6) is false at 17 points

MIX was a proposed mixed-graph induction.

- For H in Q and I independent, H/I keeps the points outside I and the edges e − I (sizes 3, 2, 1).
- Let τ_I be the least transversal of H avoiding I.
- MIX: 9τ_I ≤ 3(n − |I|) + m3 + w2·m2 + w1·m1, with (w2, w1) = (3, 6). I = ∅ is A′.

Data:
- Up to 11 points it holds for every independent I (`joba_mix.py`, `results/joba_mix.log`, 6,946 classes; exact
  bitmask computation).
- But shrinking one leaf per leaf-edge keeps τ and costs 1 per leaf, so MIX implies s ≥ (number of leaf-edges). That
  fails on 30 Q8-free slack-2 classes at 17 points with 3 leaf-edges (`joba_x1.py`, `results/joba_x1.log`), e.g.

      (0,3,4) (1,5,7) (2,6,8) (3,10,14) (4,9,14) (5,9,16) (6,10,15) (7,12,16) (8,13,15) (9,11,13)
      (10,11,12) (11,15,16) (12,14,15) (13,14,16)        (leaves 0, 1, 2; MIX-slack −1)

- `joba_x2.py` (`results/joba_x2.log`): on these 30 classes the least MIX-slack over all I with at most j leaves is
  2, 1, 0, −1 for j = 0..3, so the failure is through leaves only.
- On the grid tested, MIX holds on all rows (classes ≤ 11 points and the 30 classes) exactly when w2 ≥ 3.5. The data
  force w2 ≥ 10/3.
- At w2 = 4 a leaf shrink is weight-neutral, and the extra gains that made MIX attractive disappear (for example,
  "delete v, shrink its four degree-2 neighbours" no longer pays). So no weight choice keeps the benefit.

Side results:
- The closed form for the best move with a given delete set D, e(D) + 3f0 + f1, is correct arithmetic
  (`joba_t4.py`: 31,114 cases up to 10 points, 0 mismatches; the auditor's rerun up to 11 points covered 450,808 cases).
- The census of 11 MIX-tight mixed graphs up to 11 points (`joba_t1.py`) is a small-size artefact.
- The move-depth census is in `joba_moves.py`. Every class up to 11 points has a valid move; one slack-6 11-point
  class needs length 7.
- The block shrinks are in `joba_t3.py`.

**Re-found as M3 (757-34d, on-call 44).** M3 states 9τ_X ≤ 3n + m + Σ_X (2d(x) − 3) for pairwise non-adjacent X,
where τ_X is the least size of a transversal avoiding X. It is the OUT form of MIX with w2 = 3: removing x from its
d(x) edges turns them into 2-edges and deletes one point, which gives 3d − 3 − d = 2d − 3. `m3_check.py` reproduces
both facts above:
- it holds for every X on all 118,969 members of Q up to 12 points;
- it fails exactly on the same 30 classes at 17 points (m = 14, slack 2, X = three pairwise non-adjacent leaves).

The variant **M3′** gives every leaf weight 0, that is max(2d − 3, 0). It is an open conjecture (OUT form only).
- Evidence: no violation on the near-tight file (slack ≤ 2, up to 19 points, all X). No violation on the 135 hosts
  obtained by merging two non-adjacent leaves of a near-tight class into one point, when the merge stays in Q.
- It is tight on all 135 merged hosts, with X = {merged point}. That point lies in every minimum transversal, has
  degree 2, and its host has slack 8.
- Caveat: above 12 points only near-tight hosts and their leaf merges were tested.
- Consequences: a point of degree d that lies in every minimum transversal needs slack ≥ 12 − 2d, which is sharp at
  d = 2 by the merged hosts. On a leafless member, M3′ and M3 say the same thing.
- It is not an induction scheme. With leaf weight 0, the mixed class is no longer closed under shrinking.

## 6. Positive leftovers (data only, for later use)

- **CAP rehearsal** (`joba_h123.py`, `results/joba_h123.log`).
  - Setting: N is a slack-1 class at 17 points or a leafless class of the 19-point sample. A cap is four new points
    x, y, z, y0 with edges xyz, x y0 a, y y0 b, z y0 c and y0 Q1.
  - Over every cap (2,783,270 in all), some minimum transversal of N meets Q1 and contains two of a, b, c. Zero
    failures.
  - In the blocks, N = H − {x,y,z,y0} has 10 points and slack 1. In 10 of the 11 cases with d(y0) = 4, N has a leaf
    and a 2-edge cut (`joba_h1b.py`).
- **Lemma FLEX** (hand proof by the idea seat, given below; the proof is NOT audited here, only the check in
  `joba_h123.py` is).
  - Statement: let R in Q be smaller than a smallest T* counterexample, with a non-adjacent pair P that no minimum
    transversal meets, s(R) ≤ 7, and some (τ(R)+1)-transversal meeting P. Then every point lies in a
    (τ(R)+1)-transversal meeting P.
  - Proof sketch. Let R_P be R plus a pendant edge on P (one new point). Then τ(R_P) = τ(R) + 1 and
    s(R_P) = s(R) − 5 ≤ 2. Suppose u lies in no (τ(R)+1)-transversal meeting P and in no minimum transversal of R.
    Then u is forced in R_P, so s(R_P) ≥ 3 by FD. That is a contradiction. If u lies in a minimum transversal T,
    then T plus a point of P works.
  - Checks: it held on all 1,642 (R, P) cases from the larger sides of 2-edge cuts of slack-1 classes (815 distinct R).
  - Pairs u, w in no common such transversal are always adjacent with degree sum ≤ 5 in R + pendant edge on P.
- **EDGE3 stars in blocks** (EDGE3.md, `joba_f123.py`): all 12 all-degree-2 edges of the blocks are T7 stars with
  s(B) = 5 and t = 1.
- **Slack-1 classes at 17/19 points** (`joba_nest.py`, `joba_cuts2.py`): each is a slack-1 core on 10/12 points plus a
  slack-7 piece across a 2-edge cut. Under unblocked degree-2 moves, a 2-cut side that the move avoids always survives
  as a cut side (`joba_g2.py`).
- **Atom pieces** (`joba_g1.py`): among atoms of slack ≤ 2, P1 (an edge of three degree-2 points) holds 92%. P3 (all
  degree-2 moves blocked) is always blocked by linearity alone.
