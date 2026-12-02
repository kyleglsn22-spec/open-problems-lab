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
| slack ≥ 8 | 474 (456 at s(H) = 0, 16 at −1, 2 at −3) |
| impossible | 160, all at s(H) = 0 |

Reading:
- The 3-edge cut case is **equivalent to a family of statements "high cost on the crossing parts needs high slack"**:
  for example, "a member of Q with three points pairwise in no common minimum transversal, plus slack 1, is small".
  These are of the same kind as F3 ("three forced points need slack 7"), one level more general. Small pieces never
  realise the costly low-slack profiles that the survivors need, but nothing here proves they can't occur in large
  pieces.
- Even the strongest assumption leaves 160 profiles at s(H) = 0. A check on the most common family (K three points,
  R three pairs through one point, t = 1) glued the smallest realisations: they give 14-point blocks (slack 0, not a
  counterexample) or webs with an F₇. So s(H) = 0 with a 3-edge cut looks like "block-shaped" gluing and needs its
  own argument.
- A first gluing check without δ produced a non-sparse web (side K a single edge, the `EDGE3.md` situation). That is
  why δ is in the census.

## 3. Limits

- Sides of a 3-edge cut need not be connected. The census has only connected classes, so a disconnected side's
  profile is not looked up (it would combine the profiles of up to three components).
- 12-point classes enter only up to slack 7, and nothing above 12 points enters at all.
- "Dominates" compares c and δ only. A census class that dominates a profile is not checked to glue into a member of
  Q with the other side.

## 4. What would close 3-edge cuts

A proof of the profile-slack statements behind the "impossible" row, plus an argument for the 160 profiles at
s(H) = 0. These sit next to F3 in `CONJB.md` and `CASEB.md`. Atoms with a 3-edge cut are therefore not easier than the
F3 leftovers, and an attack on atoms in general (4-edge-connected, n ≥ 29) cannot get round this either.
