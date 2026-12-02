# The census assumption for 3-edge cuts: which statements it really uses (notes 757-58, data)

Status: §1 is **data and bookkeeping, not a proof**. It turns the "unseen profiles are impossible" assumption of
`ATOM3.md` §§2–7 into an explicit, finite list of side statements and measures which of them carry the weight.

Setting and notation as in `ATOM3.md` §§1–2: H a smallest T* counterexample, an atom (given F3), with a 3-edge cut
V(H) = K ⊔ R. For a side X, its three crossing *parts* (a point or a pair each) have a sharing pattern, a cost vector
c over the 7 nonempty sets of parts (least extra cost over τ(X) of a transversal meeting those parts), and δ (least
|S| − e[S] over point sets S holding every crossing point of X).

## 1. The statements the census lookup uses (757-58)

`atom3b_needs.py` (log `results/atom3b_needs.log`) reruns the survivors of `atom3_profiles.py` (9,934 profile pairs)
against the census of `atom3_census.py` (rebuilt: 7,283 classes, 7,950 profiles, same as before) with the
disconnected gadget G0 counted, as in `atom3_phi.py ... 99 g0`. For each pair and each δ split that the census
kills, it records which side statements the kill uses, in the form

  **(pattern, c, δ ≥ d) ⇒ s(X) ≥ v**,

with v the least value that does the job, never above the least census slack of a dominating profile. A statement
counts as a gap only when v exceeds the proven local bound L (`side_lower`, `block_ok`). Statements implied by another
one with a weaker hypothesis (same pattern, c and d pointwise smaller, v at least as large) are removed.

**Result.**
- **51 statements** (354 before removing implied ones) in **15 shape families**. The 160 STAR3 pairs are the only
  survivors left, as before (`ATOM3.md` §5).
- **The census assumption is much weaker than "unseen profiles are impossible".** Every statement only asks for a
  finite slack v between 1 and 15, usually 2 to 4 above what is already proved. 33 of the 51 concern profiles that no
  census class realises, but none of them needs impossibility.
- **No statement contains F3.** A statement implies a case of F3 only if its parts are three single points, its
  hypothesis is no stronger than "three forced points" (c ≤ 1 everywhere) and v ≥ 7. None of the 51 does.
- **Two kinds of statement.**
  - *Forced kind* (18 statements): every crossing part is forced in X (c = 1 on each single part), and the extra cost
    of meeting several parts is high. They ask for more slack than F3 and Theorem 10 give (L = 7 to 11, v = 7 to 15).
    Example: three forced points, two of which cost 2 to meet together, need s ≥ 9 (proved: 7). Hardest: three
    disjoint forced pairs, any two costing 2 together, need s ≥ 15 (proved: 11; the census has one at exactly 15).
    These are *strengthenings* of F3-type statements with stronger hypotheses (costs that add up). They look like
    "independent forced gadgets have additive slack", not like F3 itself.
  - *Co-optimality kind* (33 statements): the parts can each be met by a minimum transversal but not together.
    Example: three points of X pairwise in no common minimum transversal, with δ ≥ 3, need s ≥ 3 (proved: 1); with
    δ ≥ 4, s ≥ 5. These are of the PAIR-E / Lemma 11 kind.
- **Which families carry weight** (survivor pairs that come back when a family is assumed only at its proven bound):

| dropped | pairs revived (of 9,934) |
|---|---|
| nothing | 0 |
| all forced-kind statements | 2,642 |
| all statements with any forced part | 6,582 |
| everything (local bounds only) | 9,934 |
| single shape families | 0 to 688 each; one family (a point plus two pairs through it) is not needed at all |

**Reading.**
- The route is not blocked by F3: nothing on the list is F3 or contains it. But nothing on the list is free either:
  every family except one is used, and about a quarter of the survivors rely on the forced kind.
- The forced kind is the natural first target, because it has a common shape: several forced parts whose joint cost is
  additive. A lemma "additive forced cost gives additive slack" (for example via Lemma 8 and FD applied to one part at
  a time) would cover most of the 18.
- The co-optimality kind sits next to Lemma 11 (PAIR-E) and the pairwise non-co-optimal triples of `ATOM3.md` §§5–7.

**Limits.** Same as `ATOM3.md` §3: connected census classes only (G0 added by hand), nothing above 12 points, and
"dominates" compares c and δ only. The list is the set of statements the census lookup uses; a proof may use a
different split between the two sides of a pair (pairs marked `opt` in the log can be killed from either side).
