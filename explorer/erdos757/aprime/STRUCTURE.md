# Structure of a smallest counterexample to T* (notes 757-26)

This file assembles the pieces proved and audited on 2026-11-30 (notes 757-16 to 757-24) into one conditional
theorem. **It contains no new mathematics.** It states exactly what has been proved, under which minimality order,
and which part is computation. **It is not a proof of A′, and it is not progress on the value 5/9 by itself:** both
reductions below land on the same open statement F3, which is not proved.

## Setting

- **Class C.** Linear 3-uniform hypergraphs with e[S] ≤ |S| − 2 for every vertex set S with |S| ≥ 2, containing no
  copy of the F₇ configuration {012, 034, 056, 135, 246}.
- **Q8.** The 8-point configuration (0,3,5) (0,4,6) (1,4,5) (1,6,7) (2,3,6) (2,5,7). Equivalently (README, Lemma 1),
  two "twin" points x, y whose three edges each split the same 6-set into pairs.
- **Q** is the set of Q8-free members of C.
- **Slack.** s(H) = 3n + m − 9τ(H), where τ is the transversal number. Slack adds over components.
- **Blocks.** The nine 14-point members of Q with slack 0 (n = 14, m = 12, τ = 6).
- **Forced point.** A point that lies in no minimum transversal.
- **A′.** Every H ∈ Q has s(H) ≥ 0. A′ implies Conjecture A for (4,5)-sets, hence c = 5/9 exactly for Erdős #757
  (README, `../tight/TIGHT.md`).
- **T\*.** Every connected H ∈ Q has s(H) ≥ 1, except the nine blocks. T\* implies A′. Because slack adds over
  components and an isolated point has slack 3, this is equivalent to README's form s(H) ≥ nb(H) for every H ∈ Q,
  connected or not (nb counts the components that are not blocks). That form is the one Lemma EC applies to H − g,
  which may be disconnected.
- **F3.** Every connected member of Q with slack exactly 6 has at most two forced points.

For a hypothesis on smaller members we write "F3 below n" for "F3 holds for every member of Q with fewer than n
points".

**Minimality order.** H is a counterexample to T\* that is least in (n, m), lexicographically. That is, it has the
fewest points, and among those the fewest edges. Every clause below uses only this one order. Clauses (i)–(iv) need
only minimality in n. Clauses (v) and (vi) use the edge count too, through Lemma EC.

## Theorem (structure of a smallest T* counterexample)

Let H be a counterexample to T\* that is least in (n, m). Then:

1. **(i) Size.** n ≥ 29.
2. **(ii) Shape.** H is connected, is not a block, has s(H) ≤ 0, and has no cut vertex.
3. **(iii) Leaves.** If H has a leaf, then there is a connected M ∈ Q with at most n − 3 points, s(M) = 6, and at
   least three forced points, pairwise sharing no edge. In particular, if H has a leaf then F3 fails below n.
4. **(iv) Small edge cuts.** Suppose V(H) splits into two parts, each containing an edge, with at most two edges
   crossing between them. Then F3 fails below n: there is a connected M ∈ Q with fewer than n points, s(M) = 6, and
   at least three forced points.
5. **(v) Critical edges (Lemma EC).** For every edge g, τ(H − g) = τ(H) − 1. In H − g the three points of g are forced
   and pairwise share no edge.
6. **(vi) Edges of three degree-2 points (Lemma EDGE3).** Let g = xyz be an edge with d(x) = d(y) = d(z) = 2, and let
   B = H − {x,y,z}. Then τ(H) = τ(B) + 1 + t with t ∈ {1, 2}.
   - If t = 1, then s(B) = 5 + s(H), and B with the three outside pairs is a regime-(I) piece of `CASEB.md` §8.3.
   - If t = 2, then all three pairs are forced pairs of B, and 11 ≤ s(B) = 14 + s(H) ≤ 14.

**Corollary.** If F3 holds for every member of Q with at most 28 + k points, then every counterexample to T\* least
in (n, m) with n ≤ 29 + k is an **atom**: connected, leafless, with no cut vertex and no partition crossed by at most
two edges (an edge on each side). In particular, if F3 holds then T\* (and so A′ and 5/9) reduces to showing that no
atom on 29 or more points has slack ≤ 0.

## What each clause rests on

| Clause | Proof | Where | Internal audit |
|---|---|---|---|
| (i) | Computation, see "Computation behind (i)" below. | `../cell25/`, `../tight/TIGHT.md`, README Theorem 6 | 757-13 PR 351, 757-14 PR 835, 757-15 PR 1363 and PR 2592, README PR 3115 |
| (ii) | Hand. Components and the cut-vertex argument with slacks. | README, Theorem 6 (757-16) | recorded audit: the review on PR 3870 rechecked the Theorem 6 proof step by step (PR 3115 carried no recorded review) |
| (iii) | Hand. Theorem 6 leaf items give the gadget; Theorem 7 gives s(L) = 6 with 3–4 forced attachment points in L = H − {u,a,b}; Lemma 8 puts them in one component M (spread over components they cost ≥ 8 > 6); Theorem 10 gives s(M) = 6; Lemma 14 gives non-adjacency. | README Theorems 6, 7, 10; Lemmas 8, 9, 14 | pass: review on PR 3870 (Thm 6), PR 3139 (Thm 7, Lemma 8), PR 3378 (Lemma 9, Thm 10), PR 3829 (Lemma 14) |
| (iv) | Hand. Lemma CUT2 and Theorem CUT, all cut types (one crossing edge, two at one point, two standard, two mixed). The only surviving profile is s(K) = 1, s(R) = 6 with ≥ 3 forced points in one component of R. | `JOBA.md` §4 (757-23) | pass, PR 3848 |
| (v) | Hand. Lemma EC. | `JOBA.md` §1 (757-23) | pass, PR 3848 |
| (vi) | Hand. Lemma EDGE3 (1)–(3). Uses (v). | `EDGE3.md` (757-24) | pass, PR 3851 |

**Computations used inside the hand proofs.**
- Fact P: any two points of a block lie in a common minimum transversal. Exhaustive over the ten 14-point sets,
  `block_pairs.py`.
- The list of the nine blocks: `../slack/blocks.py`. It holds ten 14-point sets, because MT (Ma–Tang) is isomorphic to S5.

**T\* hypotheses on smaller members.**
- Lemmas 9 and 14 and Theorem 10 assume T\* for members with at most n(M) + 1 points.
- In (iii), n(M) ≤ n − 3. In (iv), the pieces have at most n − 1 points, counting the extra pendant point.
- So minimality of H in n supplies all of these. Lemma EC applies T\* to H − g, which has n points and m − 1 edges, so
  it uses the edge count.

**Computation behind (i).** T\* holds for every member of Q with at most 28 points. This rests on two facts.
- A′ holds up to 30 points. I11 (11τ ≤ 3n + 2m) holds on C for n ≤ 30 (757-13/14, the lab's own engine, independent
  of the outside computation). Together with the (25,23,11) cell (757-12), this gives A′ for n ≤ 30.
- At every tight cell up to 28 points, the Q8-free classes are exactly the realisable ones (757-15 and its addendum,
  PR 2592). The only connected Q8-free tight classes up to 28 points are the nine blocks (README, Theorem 6).
- The cell (30,27,13) was not finished, which is why (i) stops at 28 rather than 30.
- Caveat, carried from the ledger: PR 2592 passed with a limit. Its 56 classes were checked independently, but
  completeness of the (28,24,12) cell rests on the audited engine, because the from-scratch rerun stopped at the
  2-hour limit. So (i) is as strong as that engine.
- These computations were run by the lab's burst seats. As far as the ledger records, no outside helper chunks fed
  them.

## The exact form of F3, and what is NOT assumed

- F3 is used exactly as stated above: connected, in Q, slack exactly 6, at most two forced points, with adjacency
  allowed (Lemma 14 shows two co-edged forced points already cost 7).
- (iii) and (iv) produce a violation of F3 on fewer points. Nothing else is assumed.
- The theorem does **not** use anything from `CONJB.md` (757-20) or `CASEB.md` (757-22). Those notes are partial
  attacks on F3 itself. They cut a smallest F3 counterexample down to explicit leftover cases, all still open:
  - the tight family (A) at 9k + 2 ≥ 29 points ((B3′) is dead by `GAD.md` §G13);
  - the base cell (28,25,12);
  - (the star cases are now dead: (S-b) at both piece slacks by `GAD.md` §G9 and §G11, and (S-a) by §G12. Regime (I) is the star
    only by `GAD.md` §G8 (PR 3920), so the Pasch and other N = 5, 6 pieces are dead in that setting);
  - ((B1) is now dead by `GAD.md` §G14);
  - hull size c = 14, and failures of (K1)/(K2);
  - F₇ and Q8 blockers with many one-door links. By `DOORS.md` (PR 3925), only a single outside piece carrying
    all t = 5 or 6 links is left (F₇), or all six (Q8). This also covers an F₇/Q8 copy with a sparsity circuit,
    P ⊆ S0 (`DOORS.md` §7, 757-34c).

  F3 itself holds on all connected members of Q up to 12 points (`forced_vertices.py`, 118,969 classes). By the
  converse of Theorem 7 (README), it also holds in the leaf-gadget form for every L with at most 25 points.
- Conjectures LP and PAIR-E (README) would also close the leaf case, but they are not used here.

## What remains for A′ along this route

1. Prove F3, through the leftover cases listed above.
2. Prove that no atom on 29 or more points has slack ≤ 0.

`NEGATIVE.md` (757-25) records the routes to item 2 that failed. In particular, atoms with slack 1 exist on 21
points, so item 2 cannot be done by bounding the size of low-slack atoms.
