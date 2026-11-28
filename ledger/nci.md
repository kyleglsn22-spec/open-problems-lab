---
problem: Non-Cancelling Intersections conjecture (Amarilli–Monet–Suciu): smallest lattice without a winning da-tree
source: https://arxiv.org/abs/2608.27416 (Wilhelm, v2, 31 Aug 2026, Open Problem 1); conjecture arXiv:2401.16210
lean_statement: Lab/NCI/DATree.lean (`NCIConjecture`, da-trees, Möbius function; stated by us from Wilhelm §2–3)
status: conjecture refuted (Wilhelm); explicit counterexamples (ours) with 505,523 elements (NCI-1, Lean NCI-3) and 238,331 elements (NCI-4, Lean)
---

# Non-Cancelling Intersections: an explicit small counterexample

## Statement
A *da-tree* for a finite lattice `P` is a binary tree whose leaves are labelled by the down-sets `S_v = ↓v` with
`v ≠ ⊤` and `μ(v) ≠ 0`, and whose internal nodes are disjoint unions or differences `A ∖ B` with `B ⊆ A`. It is
*winning* if the root is `P ∖ {⊤}`. The NCI conjecture (in its lattice form, Wilhelm Remark 3.4) says every finite
lattice has a winning da-tree. Wilhelm proved it false for `P_{p,𝔪}` with a random marking and `p ≥ 10⁵`
(about `10¹⁵` elements, no explicit marking), and asked for the smallest lattice without a winning da-tree.

## Known results
| Result | Reference | Checked by us? |
| --- | --- | --- |
| NCI fails for left-linear da-trees (bound `10^10^10^2215`) | Wilhelm 2608.19414 | No |
| NCI fails; some `P_{p,𝔪}`, `p ≥ 10⁵`, about `10¹⁵` elements | Wilhelm 2608.27416, Thm 8.1 | We reuse Lemmas 4.2 (generalized), 5.1, 6.1 and Remark 3.4 (read, not formalized) |
| Independent equivalent refutation (tower-type prime) | A. Walz, private communication cited by Wilhelm | No |

arXiv search 2026-11-28: no later paper on the problem.

## Claims
| ID | Claim | Author (person + AI/model) | Status | Evidence |
| --- | --- | --- | --- | --- |
| NCI-1 | `P_{79,𝔪}` with 13 marked points per line and the explicit marking `m(y=ax+b) = {x − a mod 79 ∈ [0,12]}`, `m(x=c) = {y ∈ [0,12]}` has **505,523 elements and no winning da-tree**: to our knowledge (arXiv search 2026-11-28) the first explicit counterexample to the NCI conjecture, about `2 × 10⁹` times smaller than the published one | Kyle + Claude (Opus 5.5), 2026-11-28 | paper proof + exact computation; internal audit pass with notes | `explorer/nci/README.md`, `explorer/nci/explicit.py`, `audit/nci_check.py` |
| NCI-2 | Same construction, `p = 67`, `w = 12`: `P_{67,𝔪}` (309,743 elements) has no winning **left-linear** da-tree | same | paper proof + exact computation; internal audit pass with notes | same, `python3 explicit.py 67 12 left` |
| NCI-3 | Lean: `¬ NCIConjecture` (and `¬ NCIConjectureLeftLinear`) via `P_{79,𝔪}` (13 marked points per line, all 78 pairs; Wilhelm's `w` would be 14). The Lean proof covers the lattice instance, `μ(atom) = −1`, `μ(cc) = 1`, `μ(bb) = 0`, Lemma 5.3, Lemma 5.1 for this lattice, Lemma 6.1, the window lemma, the incidence identities over `ZMod 79` and the counting argument | Kyle + Claude (Opus 5.5), 2026-11-28 | proved (Lean), internal audit pass with notes | `not_NCIConjecture` in `Lab/NCI/Lattice.lean`; `no_winning_plane_tree` in `Lab/NCI/Plane.lean` |
| NCI-4 | Lean: `¬ NCIConjecture` via Wilhelm's lattice over the projective plane `PG(2,61)` (cyclic model mod 3783, perfect difference set `D` of size 62; 12 marked points per line `l + D[0..11]`, 61 of the 66 pairs), with **238,331 elements**. New counting step: at the first node below the window, `T = A ⊔ B`, the marked points of `A` and `B` pay separately for the secants of `A` and of `B`; four integer per-line certificates rule out all 5,329 size pairs for `k = 146` | Kyle + Claude (Opus 5.5), 2026-11-28 | proved (Lean), audit pending | `not_NCIConjecture` in `Lab/NCI/PG/Lattice.lean`; `no_winning_plane_tree` in `Lab/NCI/PG/Count.lean`; `explorer/nci/pg.py` |

Statement notes for the Auditor:
- The statement is the lattice form: Wilhelm's Definition 3.1, plus his sentence "The NCI conjecture states that every finite lattice has a winning da-tree".
  - `mobius v` is defined by `μ(⊤) = 1`, `μ(v) = −∑_{u > v} μ(u)`. `S v = ↓v`.
  - Leaves are `∅`, or `v ≠ ⊤` with `μ(v) ≠ 0`.
  - `+` nodes need disjoint children; `−` nodes need the right child's state inside the left child's.
  - A tree wins if its root is `P ∖ {⊤}`.
- The link to the original set-family form (Remark 3.4) needs every element of `P_{79,𝔪}` to be a meet of level-1 elements. That is checked by hand and by `audit/nci_check.py` (small `p`), not in Lean.
- The lattice instance on `E` is built from explicit meets (`exists_meet`, 25 constructor cases). Joins are meets of upper bounds.
- NCI-2 (`p = 67`, left-linear) is not in Lean. The Lean left-linear corollary uses the `p = 79` lattice.
- NCI-4 reuses `Lab/NCI/DATree.lean` (same statement). `Lab/NCI/PG/Lattice.lean` is `Lattice.lean` with the plane
  facts swapped: points and lines are `ZMod 3783`, incidence is `q - l ∈ D`. The perfect-difference property is
  checked in the kernel with a bit mask (`diffMask_eq`) and then a counting argument (`diff_inj`). The four templates
  and the 5,329 size pairs are checked by `decide +kernel` (`tmpls_good`, `all_excl`).

## Method
The proof has three ingredients.
- **Window lemma.** Wilhelm's Lemma 4.2 works for any window `[k, 2k − 2]`, not only `[2p, 4p − 2]`.
- **Secant bound.** If every point is marked for at most `d` lines, an admissible set `T` has at most `d·|T|` secants.
- **Quadratic inequality.** `(j − 1)(2t − j) ≤ t(t − 1)[j ≥ 2]` over all lines gives at least
  `(2t(p+1)(s−p) − s(s−1)) / (t(t−1))` secants.

For `p = 79`, `d = 14` and `k = 161`, the last two conflict for every `s ∈ [161, 320]`. No probability is used. The
only change to Wilhelm's lattice is `w = 13` instead of `⌈√(2p)⌉ + 1 = 14`. Since `C(13,2) = 78 = p − 1`, all
marked pairs are used, and Lemma 6.1's proof does not depend on `w`.

## Method for NCI-4
Step 1 also gives the first `+` node `T = A ⊔ B` whose larger child drops below `k`: `|B| ≤ |A| ≤ k − 1 < k ≤ |A| + |B|`,
all three admissible. Per line, with `x = |A ∩ ℓ|`, `y = |B ∩ ℓ|` and `α`, `β` the marked points of `A`, `B` on `ℓ`:
`α ≥ [x ≥ 2]`, `β ≥ [y ≥ 2]`, `α + β ≥ [x = y = 1]`, and `Σ α ≤ 12|A|`, `Σ β ≤ 12|B|` (each point is marked by exactly 12
lines). A template `z₁[x≥2] + z₂[y≥2] + z₃ f(x,y) ≥ u₀ + u₁x + u₂x(x−1) + u₃y + u₄y(y−1) + u₅xy`, with
`f = [x≥2] + [y≥2] + [x=y=1]`, checked on all `x + y ≤ 62`, sums to an inequality in `|A|, |B|` via the moment identities.
Four templates (found as LP dual certificates, `explorer/nci/pg_lp.py`) contradict every size pair. The method
fails at `q = 59`.

## Dead ends and limits
- Plain SAT (CaDiCaL) on "no admissible set in the window" for random markings finds admissible sets for `p ≤ 23`. It
  times out at 25 minutes for `p = 29, 31, 37, 41`, so smaller counterexamples are not ruled out.
- Within the one-set counting method `AG(2, p)` needs `p ≥ 79` and `PG(2, q)` needs `q ≥ 73`. The two-set method
  (NCI-4) reaches `PG(2, 61)` and fails at `PG(2, 59)`; prime powers `64` (274,628 elements) also work but are larger.
- Next steps: a Lean formalization looks feasible. It would need da-trees, Lemma 5.3/5.1 (a signed leaf count), the
  lattice `P_{79,𝔪}` with its Möbius values, and the incidence identities over `ZMod 79`.
