# An explicit small counterexample to the Non-Cancelling Intersections conjecture

**Problem.** Wilhelm (arXiv:2608.27416, v2, 31 Aug 2026) refuted the Non-Cancelling Intersections (NCI)
conjecture of Amarilli, Monet and Suciu (arXiv:2401.16210). His proof is a first-moment argument. It shows that for every prime
`p ≥ 10⁵` *some* marking `𝔪` makes his lattice `P_{p,𝔪}` a counterexample. The smallest such lattice it gives has about
`10¹⁵` elements, and no explicit marking is given. His Open Problem 1 asks: *"What is the smallest lattice on
which no winning da-tree exists?"*

**Result (claim NCI-1).** For `p = 79` and the explicit marking below (13 marked points per line), the lattice
`P_{79,𝔪}` has **505,523 elements** and admits no winning da-tree. To our knowledge (arXiv search, 2026-11-28) it is the first explicit
counterexample to the NCI conjecture, about 2 × 10⁹ times smaller than the published bound. The proof is elementary: a counting argument that replaces
the probabilistic Lemma 7.2, plus a one-line generalization of Lemma 4.2. The only computation is exact integer
arithmetic. For left-linear da-trees (toggle sequences, the setting of Wilhelm's earlier paper arXiv:2608.19414) the
same argument gives `P_{67,𝔪}` with **309,743 elements** (claim NCI-2).

**Smaller (claim NCI-4, Lean-checked).** The same lattice built on the projective plane `PG(2,61)` instead of an
affine plane has **238,331 elements** and no winning da-tree. The proof sharpens Step 2 below by looking at the two
children of one node at once (see "Smaller: `PG(2,61)`" further down). `Lab/NCI/PG/` proves `¬ NCIConjecture`
from this lattice, so it is now our smallest explicit counterexample.

This is an upper bound for Open Problem 1, not the exact minimum. **NCI-1 is Lean-checked** (claim NCI-3): `Lab/NCI/` proves
`¬ NCIConjecture` from this lattice. NCI-2 is paper proof plus exact computation only.

## Setup (Wilhelm §2, §4, §6)
- `F_p²` has `p² + p` lines, each with `p` points. Every point lies on `p + 1` lines, and two points lie on exactly one line.
- A *marking* assigns to each line `ℓ` a set `𝔪(ℓ) ⊆ ℓ`. A set `T` is *admissible* if every line meeting `T` in at least 2
  points (a *secant*) contains a point of `T` marked for that line.
- The lattice `P_{p,𝔪}` (Wilhelm §2, from [2, §5]) consists of the following elements:
  - `⊤` and `⊥`;
  - one level-1 element `a_q` for each point `q`;
  - for each line `ℓ`, a level-3 element `b_ℓ` and `p − 1` level-2 elements `c_{ℓ,z}`. Each `c_{ℓ,z}` sits between `b_ℓ` and two
    distinct marked points of `ℓ`. The pairs used are distinct and together cover `𝔪(ℓ)`.

  Then `μ(b_ℓ) = −(1 − p + (p − 1)) = 0`, so `b_ℓ` never labels a leaf.
- **Lemma 6.1 (Wilhelm).** If `P_{p,𝔪}` has a winning da-tree, then there is a binary tree with these properties: its leaves
  are single points or `∅`; its internal nodes are disjoint unions (`+`) or differences `A ∖ B` with `B ⊆ A` (`−`); every
  node's point set is admissible; and the root is all of `F_p²`. The proof uses Wilhelm's Lemma 5.1, which holds for every
  lattice. Beyond that it uses only the structure of `P_{p,𝔪}` above (leaf types, `μ(b) = 0`, gadget `L` = line,
  `M = 𝔪(ℓ)`). The value of `w = |𝔪(ℓ)|` enters only through two conditions that the construction needs:
  `C(w,2) ≥ p − 1` (distinct pairs covering `𝔪(ℓ)`), and `w ≤ p − 2` (for Remark 3.4).

Wilhelm fixes `|𝔪(ℓ)| = w := ⌈√(2p)⌉ + 1`. We take `w = 13` for `p = 79`, the least `w` with `C(w,2) ≥ p − 1`. Here
`C(13,2) = 78 = p − 1`, so the `78` level-2 elements of a line use **all** pairs of its marked points. Everything else in
the construction is unchanged, so Lemma 6.1 and its proof apply verbatim. Every element of `P_{79,𝔪}` is a meet of level-1
elements, which Remark 3.4 needs:
- `c` is the meet of its two parents;
- `b_ℓ` is the meet of two unmarked points of `ℓ` (`79 − 13 = 66` of them);
- `⊥` is the meet of three non-collinear points.

`lattice.py` checks all of this by brute force (lattice, `μ`, meets of level-1 elements) for random markings at
`p = 5, 7`. The Auditor's independent `audit/nci_check.py` checks the explicit marking rule at `p = 7, 11`, where all
marked pairs are used, as at `p = 79`.

## The marking
- Non-vertical line `y = ax + b`: mark the 13 points with `(x − a) mod 79 ∈ {0, …, 12}`.
- Vertical line `x = c`: mark the 13 points with `y ∈ {0, …, 12}`.

A point `(x, y)` is then marked for exactly 13 non-vertical lines (one for each slope `a ≡ x − i`, `0 ≤ i ≤ 12`). It is
also marked for its vertical line when `y ≤ 12`. So **every point is marked for at most `d = 14` lines** (5,214 points for 13
lines, 1,027 for 14).

## Proof that no winning da-tree exists
**Step 1 (window lemma; Lemma 4.2 with `2p` replaced by any `k`).** Let `2 ≤ k ≤ p²`. Every winning plane da-tree has an
admissible node with `k ≤ |T| ≤ 2k − 2`.

Proof: walk down from the root, always into a child that has at least half of the current node's points. At a `+` node one
of the two parts has at least half. At a `−` node the left child contains the node. The sizes go from `p² ≥ k` down to at
most 1, so some step goes from size `≥ k` to size `< k`. The node before that step has size at most `2(k − 1)`.

**Step 2 (secants are few).** Let `T` be admissible and let `N` be its number of secants. Each secant `ℓ` contains a point
`q ∈ T` marked for `ℓ`. Map `ℓ ↦ (q, ℓ)`; this map is injective, and each `q` occurs at most `d` times. So `N ≤ d·|T|`.

**Step 3 (secants are many).** Let `|T| = s` and let `j_ℓ = |T ∩ ℓ|`. Then `Σ_ℓ j_ℓ = s(p+1)` and
`Σ_ℓ j_ℓ(j_ℓ − 1) = s(s−1)`. For every integer `t ≥ 2` and every integer `j ≥ 0`:

    (j − 1)(2t − j) ≤ t(t − 1)·[j ≥ 2],

because for `j ≥ 2` the difference is `−(j − t)(j − t − 1) ≤ 0`, and for `j ∈ {0, 1}` the left side is `≤ 0`. Summing over all
`p² + p` lines gives

    t(t − 1)·N ≥ 2t(p + 1)(s − p) − s(s − 1).

This inequality is the dual of the linear program "fewest secants for given `Σ j` and `Σ j(j−1)`". `count.py` solves that LP
in floating point; its optimal duals agree numerically with these quadratics (not part of the proof).

**Step 4 (the numbers).** Take `p = 79`, `d = 14` and `k = 161`. For every `s` in `[161, 320]` some `t ∈ {3, 4, 5}` gives
`2t·80·(s − 79) − s(s − 1) > 14·s·t(t − 1)`. This contradicts Steps 2 and 3, so no admissible set has size in `[161, 320]`.
By Step 1 there is no winning plane da-tree. By Lemma 6.1, `P_{79,𝔪}` has no winning da-tree. (`explicit.py` checks the
marking and every `s` with exact integers.)

**Left-linear case (NCI-2).** In a left-linear da-tree every right child is a leaf, so the plane states change by at most
one point per step. (Lemma 6.1 keeps the tree shape and sends leaves labelled `c`, `⊥` or `∅` to `∅`, so every right child
of the translated tree holds 0 or 1 points.) Between `∅` and the root `F_p²` they pass through every size, so a single forbidden size suffices. With
`p = 67`, `w = 12` (`C(12,2) = 66 = p − 1`) and the same marking rule (`d = 13`), every `s` in `[158, 231]` is forbidden. So
`P_{67,𝔪}` (309,743 elements) has no winning left-linear da-tree.

## Smaller: `PG(2,61)`, 238,331 elements (claim NCI-4)
**The plane.** `PG(2,61)` has `n = 61² + 61 + 1 = 3783` points and `3783` lines, every line has 62 points, every point
is on 62 lines, and two points lie on exactly one line. We use the cyclic (Singer) model: points and lines are residues
mod 3783, and `q` lies on `l` iff `q − l ∈ D`, where `D` is a perfect difference set of size 62 (every nonzero residue
is `d − d'` for exactly one pair from `D`). `pg.py` computes `D` from a primitive cubic over `GF(61)`.

**The lattice.** A variant of Wilhelm's construction (projective instead of affine plane), but with lines of 62 points: a line needs `62 − 1 = 61` level-2
elements to get `μ(b_ℓ) = 0`. We mark 12 points per line, `𝔪(l) = l + {D[0], …, D[11]}`, and use 61 of the
`C(12,2) = 66` pairs (all except `(0,j)`, `1 ≤ j ≤ 5`). Then every point is marked for **exactly** 12 lines (the
affine marking needed 14 at `p = 79`). Size: `1 + 3783 + 3783·61 + 3783 + 1 = 238,331`. Every element is still a
meet of level-1 elements (`b_ℓ` is the meet of two of the 50 unmarked points of `ℓ`).

**The new counting step.** Step 1 actually gives more than a node in a window. Walking down as before, the first step
that goes below `k` leaves a `+` node `T = A ⊔ B` with `|B| ≤ |A| ≤ k − 1` and `|A| + |B| ≥ k`, and `A`, `B`, `T` are all
admissible. On a line `ℓ` write `x = |A ∩ ℓ|`, `y = |B ∩ ℓ|`, and `α`, `β` for the numbers of points of `A`, `B` on `ℓ`
marked for `ℓ`. Admissibility gives `α ≥ [x ≥ 2]`, `β ≥ [y ≥ 2]`, and `α + β ≥ 1` when `x = y = 1`. The marked points
of `A` serve at most `12|A|` lines in total, those of `B` at most `12|B|`. This is stronger than Step 2 for `T`
alone: a line that is a secant of both `A` and `B` needs two marked points. With the moment identities
`Σ x = 62|A|`, `Σ x(x−1) = |A|(|A|−1)`, the same for `B`, and `Σ xy = |A||B|`, a linear program decides whether
sizes `(|A|, |B|)` are possible. For `k = 146` every one of the 5,329 size pairs is impossible, and four integer
certificates (per-line quadratic inequalities, listed in `pg.py` and `Lab/NCI/PG/Count.lean`) cover them all.

The old one-set argument needs `PG(2,73)` (405,227 elements) with the Singer marking. The two-set argument works for
`q = 61` and fails for `q = 59` (`python3 pg_lp.py 59 12`, a floating-point LP run, so not a proof that nothing smaller works).

## How small can this method go?
- `count.py` (and `count2.py` for other planes) finds the least prime with a window that works, given a marking with
  `d = w + 1`. In `AG(2, p)` that prime is `p = 79`. No window with `k ≤ 12p` works for any prime `p < 79`, nor for `p = 83`
  (where `w` jumps to 14). The marking rule above attains `d = w + 1` for every `p`.
- With only Steps 2–3, the projective plane `PG(2, 73)` with a Singer marking (`d = w = 13`) would give 405,227 elements.
  The two-set argument above does better and reaches `PG(2,61)` (238,331 elements, NCI-4). It fails at `q = 59`.
- Within this lattice family the pair gadget is forced: a short Möbius computation shows that if the elements
  between `b_ℓ` and the points must keep the blocking property, then the points above each minimal one form a
  partial linear space on the marked points, so `C(w,2) ≥ (line size) − 1` cannot be avoided (not part of any claim).
- Plain SAT search for small `p` (`medsat.py`, `win.py`) finds admissible medium-size sets up to `p = 23` for random markings,
  and times out (25 min) at `p = 29`–`41`. So the true minimum may well be much smaller than 79. Proving that would need
  ideas beyond Steps 2–3.

## Files
Dependencies: `explicit.py` and `pg.py` use only the standard library; `pg_lp.py` needs numpy and scipy. `count.py` and `count2.py` need numpy and scipy;
`medsat.py`, `win.py` and `lattice.py` (which imports `medsat`) need python-sat.

| File | Purpose |
| --- | --- |
| `explicit.py` | The marking, the degree bound `d`, the window check (exact integers). `python3 explicit.py` (p = 79), `python3 explicit.py 67 12 left` (left-linear case, p = 67) |
| `count.py`, `count2.py` | LP lower bound on secants. Smallest working prime for `AG(2,q)` and `PG(2,q)` |
| `lattice.py` | Builds `P_{p,𝔪}` and brute-force checks lattice, `μ(b) = 0`, `μ(c) = 1`, meets of level-1 elements (small `p`) |
| `medsat.py`, `win.py` | SAT search for admissible sets in a window (random markings, small `p`) |
| `pg.py` | NCI-4: Singer difference set mod 3783, the marking (every point marked exactly 12 times), lattice size, the four templates and all 5,329 size pairs (stdlib, exact) |
| `pg_lp.py` | How the four certificates were found (LP over line types, numpy + scipy); `python3 pg_lp.py 59 12` shows the method fails at `q = 59` |
| `../../audit/nci_check.py` | The Auditor's independent checker (stdlib, `--big` for `p = 79`, `67`) |
