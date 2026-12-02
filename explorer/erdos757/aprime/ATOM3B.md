# The census assumption for 3-edge cuts: which statements it really uses (notes 757-58, data)

Status: **data and bookkeeping, not a proof.** §1 turns the "unseen profiles are impossible" assumption of
`ATOM3.md` §§2–7 into an explicit, finite list of side statements. §2 corrects a lookup error in `atom3_phi.py` that
made the census look stronger than it is: with the error fixed, a **second survivor shape** (12 profile pairs at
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
- **67 statements** (341 before removing implied ones) in **15 shape families**.
- **They ask for little.** Each asks for a finite slack v (1 to 15). The gap v − L over the proven bound is 1 for 24
  statements, 2 for 33, 3 for 3 and 4 for 7. Only **6 of the 67** concern a profile that no census class realises; the
  other 61 ask for at most the least slack the census actually sees (30 of them for exactly that value, so those are
  sharp on small pieces).
- **No statement contains F3.** A statement implies a case of F3 only if its parts are three single points, its
  hypothesis is no stronger than "three forced points" (c ≤ 1 everywhere) and v ≥ 7. None of the 67 does.
- **Two kinds of statement.**
  - *Forced kind* (27 statements): every crossing part is forced in X (c = 1 on each part), and meeting several parts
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
| all forced-kind statements | 3,014 |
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
label order). The survivors of `atom3_profiles.py` meet a side's parts in every order, because part i of K and part i
of R form the crossing edge h_i. `atom3_phi.py` looked profiles up in exactly that order, so it found nothing for a
reordered profile. In particular **no side with part sizes (2, 2, 1), (2, 1, 2), (2, 1, 1) or (1, 2, 1) was ever found**,
and in the "impossible" row of `ATOM3.md` §2 every mixed-size profile pair was dismissed because one of its sides
always has one of these size orders.

`perm_close` in `atom3_profiles.py` now closes the census under the six reorderings (7,950 → 15,854 profile keys), and
`atom3_phi.py` and `atom3b_needs.py` use it by default (`noperm` gives the old lookup). Corrected table
(`results/atom3_phi_perm.log`; the old one is `results/atom3_phi.log`):

| assumption for unrealised profiles | old: survivors with s(H) ≤ 0 | corrected | corrected, G0 counted |
|---|---|---|---|
| none (slack ≥ 0 only) | 9,934 | 9,934 | 9,934 |
| slack ≥ 8 | 474 | 906 | 906 |
| impossible | 160 | **172** (160 STAR3 + 12 new) | 172 (160 at −1, 12 at 0) |

**The new survivor shape (12 pairs, all one shape up to symmetry), at s(H) = 0, t = 2.**
- K meets the cut in two single points k1, k2 and a pair {k3, k4}. All four points are forced in K, any one or two parts
  cost 1 to meet, all three cost 2: c_K = (1, 1, 1, 1, 1, 1, 2). s(K) = 7, the census minimum (9 points).
- R meets the cut in pairs {r0, r1}, {r0, r2} and a point r3. All four are forced in R, c_R = (1, 1, 1, 1, 1, 1, 2),
  δ_R ≥ 3. s(R) = 8, the census minimum (5 points; the proven local bound is 7, so "s(R) ≥ 8" is one of the §1
  statements).
- The crossing edges are {k1, r0, r1}, {k2, r0, r2}, {k3, k4, r3}; r0 lies on two of them.
- The smallest R is the *bowtie* R0: a point x with edges {x, r0, r3} and {x, r1, r2} (τ = 1, the only minimum
  transversal is {x}). Gluing the smallest K and R gives 14 points at slack 0, so this is again block-shaped gluing,
  like the STAR3 pencil.
- A STAR3-style swap argument (replace R by R0, or K by its 9-point realisation; t and the slack are kept, the point
  count drops) should reduce it to "R is the bowtie" or "a 14-point block with the bowtie blown up". That argument is
  **not done**: §§5–7 of `ATOM3.md` do not cover this shape.

**What stays true.** STAR3, STAR3+ and BLOW (`ATOM3.md` §§5–7) are hand arguments about the pencil shape and do not
use the census; they are unaffected. What changes is the claim around them: under the strongest census assumption a
3-edge cut in a smallest T* atom leaves EDGE3 **and the bowtie shape above**, not EDGE3 alone.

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

**Limits.** As in `ATOM3.md` §3: connected census classes only (G0 added by hand), nothing above 12 points apart from
§3, and "dominates" compares c and δ only. A proof may split the work between the two sides of a pair differently
(pairs marked `opt` in the log can be killed from either side).
