# The star account and Conjecture CO-OPT (notes 757-28)

Status: one exact identity with its two-stage form (proved, short), one counting lemma (proved), and one conjecture
with data. Unaudited. Idea credit: the idea seat (on-call 39). **Nothing here is a step towards 9τ ≤ 3n + m on its
own.** CO-OPT is a regularity statement, like Fact P and PAIR-E, which a proof could use to route arguments.

## 1. The star account (proved)

A *star partition* of H splits the edge set into stars. A star is a set of k ≥ 1 edges through one common point,
its centre. In a linear 3-graph, k is at most the centre's degree.

**Identity.** Write def(H) = 3n − 3m = Σ_v (3 − d(v)). Then

    s(H) = 3n + m − 9τ = def(H) + max over star partitions of Σ_stars (4k − 9).

*Proof.* The centres of a star partition form a transversal, so the number of stars is at least τ. A minimum
transversal T gives a partition with τ stars: send each edge to one point of T on it. Since Σ k = m, we have
Σ (4k − 9) = 4m − 9·(number of stars), which is at most 4m − 9τ, with equality at T. Finally,
3n + m = def + 4m. ∎

- Sparsity, e[S] ≤ |S| − 2 for |S| ≥ 2 with an edge, is the same as def ≥ 6 on every sub-web spanned by a vertex set.
- With maximum degree at most 3 the stars have sizes 1, 2, 3, and the account reads
  s = def + max (3·t3 − t2 − 5·t1), where t_k counts the stars of size k.

## 2. Two-stage form for maximum degree at most 3 (proved)

- The centres of the 3-stars form a set I of degree-3 points, no two on a common edge (*strongly independent*): an
  edge through two of them would lie in two stars.
- Let R = H minus the edges at I, and let G_R be the graph whose vertices are the edges of R, two of them adjacent when
  they meet.
- A partition of R into stars of size at most 2 is the same as a matching of G_R. By linearity two meeting edges share
  exactly one point, which is the centre. Each matched pair is a 2-star and each unmatched edge is a 1-star.
- Let ν(I) be the maximum matching size of G_R, and δ(I) = m_R − 2ν(I) the number of unmatched edges. Maximising over
  the matching gives

      2s = 2·def − m + 9·max over I of (|I| − δ(I)).

- If I is maximal among strongly independent degree-3 points, every point keeps degree at most 2 in R, so G_R is a
  simple subcubic graph (each edge of R has three points of R-degree at most 2) and δ is its Tutte–Berge deficiency.

## 3. Conjecture CO-OPT

**CO-OPT.** Let M be a connected member of Q with s(M) ≤ 2. Every set I of pairwise non-adjacent points of degree ≥ 3
lies in a minimum transversal, that is, τ(M − I) = τ(M) − |I|.

- **What it says.** In the two-stage form (maximum degree ≤ 3) every maximal I is optimal. So |I| − δ(I) does not
  depend on the choice of I, and an argument may use whichever I is most convenient.
- **What it does not say.** It gives no upper bound on τ. The inequality τ ≤ |I| + τ(M − I) is trivial, and CO-OPT is
  only the reverse equality. It is a set version of Fact P (blocks) and PAIR-E (Lemma 11, slack 1).

**Lemma J-count (proved).** Let M ∈ Q and let I be pairwise non-adjacent, with A′ for M − I. If I lies in no minimum
transversal, then Σ_{v∈I} d(v) ≤ 6|I| + s(M) − 9.

*Proof.* The edges at the points of I are distinct, so M − I has n − |I| points and m − Σ d(v) edges. Since I lies in
no minimum transversal, τ(M − I) ≥ τ(M) − |I| + 1. So 0 ≤ s(M − I) ≤ s(M) − 3|I| − Σ d(v) + 9|I| − 9. ∎

So a set I is *non-trivial* when |I| ≥ 3 and Σ d(v) ≤ 6|I| + s − 9. For heavier sets, and at s ≤ 2 for all sets with
|I| ≤ 2 (J-count would need 3 ≤ s − 3 or 6 ≤ s + 3), J-count already gives CO-OPT from A′ below.

## 4. Evidence (`co_opt.py`, `results/co_opt.log`)

Data: the near-tight log, restricted to connected Q8-free classes. It reaches only 19 points: (8,2) 2, (10,1) 5,
(10,2) 71, (12,1) 219, (14,0) 9, (15,2) 30, (17,1) 10, (17,2) 7,244, (19,1) 902 classes. The nine blocks were added
separately. The test covers every admissible I with |I| = 3 and every maximal admissible I.

| slack | sets I tested | non-trivial | failures |
|---|---|---|---|
| 0 (blocks + near-tight) | 103 | 10 | 0 |
| 1 | 12,114 | 8,108 | 0 |
| 2 | 50,456 | 14,426 | 0 |

- Non-trivial sets by size: 22,223 with |I| = 3 and 316 with |I| = 4 (near-tight), plus 5 triples (blocks).
- Reader members, slack 6, for information: CO-OPT holds for every tested I on S_0 (4 sets), S_1 (63) and S_2 (774,
  with |I| up to 6).
- **Threshold over all slacks** (`co_opt_threshold.py`, all connected Q8-free classes up to 12 points): the least slack at which CO-OPT fails is 9
  for |I| = 1 (a forced degree-3 point, 10 points), **6 for |I| = 2** (two degree-3 points on 11 points), and 19 for
  |I| = 3. No admissible set with |I| = 4 occurs up to 12 points. So at these sizes CO-OPT holds up to slack 5, and the
  slack-6 bound is false. The statement is kept at slack ≤ 2, where the data above apply. Witnesses are in the log.

## 5. Side data

- `star_account.py` (PR 3886): the identity holds on all 25,346 max-degree-3 classes up to 12 points, and an audit
  recheck covered 2,886 of them independently.
- Lone edges (`co_opt.py`, T4): at (10,1) and (17,1), the 10 max-degree-3 classes in which every optimal partition has
  a 1-star use no 3-stars at all. Everything is paired except one edge, whose points have degrees (2,2,2) or (1,2,2)
  at 10 points and (2,2,3) at 17.

## 6. Lemma CO-SHARP: J-count improves by one (proved)

**Lemma CO-SHARP.** Let M ∈ Q, with T\* (in the form s ≥ nb) for every member of Q with fewer points. Let I be a set of
k ≥ 2 pairwise non-adjacent points that lies in no minimum transversal of M. Then

    Σ_{v∈I} d(v) ≤ 6k + s(M) − 10.

*Proof.*
1. By J-count, s(M − I) ≤ s + 6k − 9 − Σ d(v). Suppose Σ d(v) ≥ 6k + s − 9. Then s(M − I) ≤ 0.
2. T\* applies to M − I, which is smaller. So s(M − I) = 0, all inequalities in J-count are equalities, and
   τ(M − I) = τ − k + 1. Also nb(M − I) = 0, so every component of M − I is a block (an isolated point has slack 3).
   Write M − I = B_1 ∪ … ∪ B_j, so τ(M − I) = 6j.
3. Pick two points q, r ∈ I. A *link pair* of q is {x, y} for an edge qxy. Since I is pairwise non-adjacent, x and y
   lie in M − I. Distinct link pairs of q and r come from distinct edges.
4. Assign each link pair of q and r to a block that meets it, at most two pairs per block. By Hall's condition this
   is possible unless some j' blocks are met only by more than 2j' link pairs. Those pairs lie inside the union U of
   the j' blocks. Then U ∪ {q, r} has 14j' + 2 points and more than 12j' + 2j' edges, against sparsity.
5. In each block choose one point of each assigned pair, which is at most two points. By Fact P they lie in a common
   minimum transversal of the block. The union C of these transversals has 6j = τ − k + 1 points and meets every
   link pair of q and r.
6. C ∪ (I − {q, r}) covers M: block edges by C, edges at q and r through their link pairs, and edges at the other
   points of I directly. It has τ − k + 1 + (k − 2) = τ − 1 points, which is a contradiction. ∎

Notes.
- For k = 2 and s = 1 this is the first bound of Lemma 11 (d(p) + d(q) ≤ 3). The routing step is the one used there.
- Data check (`co_sharp_check.py`, `results/co_sharp_check.log`): over all connected Q8-free classes up to 12 points,
  no set I of 2 or 3 pairwise non-adjacent points with Σ d ≥ 6k + s − 10 fails to lie in a minimum transversal. So the
  sharpened bound is never attained there either.

**Consequences for CO-OPT (|I| = 3, all degrees ≥ 3, so Σ d ≥ 9).**
- s = 0: CO-OPT holds for triples. Any three pairwise non-adjacent points of degree ≥ 3 in a block lie in a common
  minimum transversal.
- s = 1: a failure needs Σ d = 9 (all three of degree 3).
- s = 2: a failure needs Σ d ∈ {9, 10}.
- In each remaining case, step 1 gives s(M − I) ≤ s + 9 − Σ d − 9(τ(M − I) − τ + 2). So τ(M − I) = τ − 2, and
  M − I is blocks plus non-block components of total slack 1 or 2. The routing argument needs Fact P in every
  component, and slack-1 or slack-2 components do not have it in general (Lemma 11 gives it only for non-co-edged
  pairs in leafless slack-1 members). That is the open part.
- For |I| ≥ 4 at s ≤ 2 the bound 6k + s − 10 is at least 3k, so counting alone forces nothing. CO-OPT there rests on
  the data of §4.

**Lemma 2P (idea seat, proved; parks the triple case).** In a slack-1 member K of Q, with T\* up to |K| + 2 points,
any two pairs, each lying in no edge, are met by one minimum transversal of K.

*Proof.* Add pendant edges on both pairs. The result is in Q. If no minimum transversal meets both pairs, τ rises by
1, so the slack is 1 + 8 − 9 = 0 on a component with leaves, which is not a block. That contradicts T\*. ∎

Why this does not finish the triple case. Give K capacity 2 and each block capacity 2. A Hall violation whose
neighbourhood includes K only gives |S| ≤ 2j' + (n_K − m_K), so the argument closes only when K is tight. Pairs that
straddle K and a block cannot be routed to K either: "a point plus a pair" in a slack-1 K costs 1 + 4 + 7 − 9 = 3,
which is no contradiction. CO-OPT for triples at slack 1–2 is **parked**. Even a full proof would give only the
lower-bound side on τ.

## Files

- `star_account.py`, `results/star_account.log`, `results/star_account_all.log`
- `co_opt.py`, `results/co_opt.log`
- `co_opt_threshold.py`, `results/co_opt_threshold.log`
- `co_sharp_check.py`, `results/co_sharp_check.log`
