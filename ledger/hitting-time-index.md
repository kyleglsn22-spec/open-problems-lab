# HT-1: the path does not maximize the hitting time index

**Status:** Lean-checked (`Lab/HittingTime/Main.lean`), standard axioms only.

## Statement

For a connected graph `G` with vertices `1..n`, let `E_i T_j` be the expected hitting time of `j`
by the simple random walk started at `i`. J. L. Palacios, *A new probabilistic molecular index*,
MATCH Commun. Math. Comput. Chem. 93 (2025) 499–507, defined the hitting time index
`HT(G) = ∑_{i<j} max(E_i T_j, E_j T_i)` and conjectured that among connected `n`-vertex graphs it is
maximized by the path `P_n` (and minimized by `K_n`; that half is now proved).

## Disproof (not ours)

J. L. Palacios, S. Tamura, J. Wiberg, A. Petojević, *The hitting time index: bounds, a sharp
threshold, the proof of a conjecture and the disproof of another conjecture*, arXiv:2611.34295v1
(25 Nov 2026), Section 3: the lollipop `L(6,4)` (a 4-clique with a 2-vertex path attached by an
extra edge) has `HT = 224`, while `HT(P_6) = 223`. They checked by `geng` that lollipops are the
maximizers for `n ≤ 10`.

## What Lean checks

* `IsHittingTime G h`: `h` satisfies the first-step equations `h j j = 0` and
  `h i j = 1 + (∑_{k ~ i} h k j) / deg i` for `i ≠ j`. This is the standard characterization of
  `E_i T_j`; Mathlib has no Markov-chain hitting times.
* `le_zero_of_harmonic`, `hittingTime_unique`: on every connected graph these equations have at
  most one solution (maximum principle along a walk). So `PathMaximalityConjecture` (for all `n`,
  all connected `G` on `Fin n`, any hitting-time solutions `h` for `G` and `hP` for Mathlib's
  `pathGraph n`, `htIndex h ≤ htIndex hP`) is the conjecture, not a strengthening.
* `lollipop`, `lollipop_connected`, the integer tables `tL`, `tP`, and `lollipop_hittingTime`,
  `path_hittingTime` (the equations, cleared of denominators, by `decide`).
* `htIndex_lollipop = 224`, `htIndex_path = 223`, `not_pathMaximalityConjecture`.

Existence of hitting times on a general connected graph is not proved (not needed: the two
solutions used are exhibited).

## Explorer

`explorer/hitting-time/check.py` (exact fractions) recomputes both tables and scans every labelled
graph on `n ≤ 6` vertices: the path is the maximizer for `n ≤ 5`, and at `n = 6` the only connected
graphs beating `P_6` have degree sequence `(1,2,3,3,3,4)` and `HT = 224`, i.e. `L(6,4)` (about 20 s).

## Novelty

First formal check we know of. AFTD (rainwangphy/aftd-platform) has only a tree-distance definition
`tree_hitting_time_index` citing this paper, with no theorem about `L(6,4)`; s66lem/conjectures
has a Lean file on hitting times of trees (a different question). Related work, not formal:
Caleshu/math-conjectures (`Conjectures/LollipopGraphsMaximizeHitting`, 27–28 Nov 2026) reproduces the lollipop
maximizers in Python for `n ≤ 9`. Checked 2026-11-30.
