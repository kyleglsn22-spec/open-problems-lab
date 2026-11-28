# Del Pia's Question 6.1: first attempt (2026-11-28, parked)

**Question 6.1** (arXiv:2611.28580): does a totally half-modular (THM) matrix have the Edmonds–Johnson (EJ)
property if and only if it has no minor equal to `A₃, A₄, A₆, A₆⁺, A₇`? Are there finitely many minimal
obstructions?

**Outcome:** no new obstruction found. The evidence below is consistent with the list being complete in the region
we searched, and with `A₆⁺` and `A₇` being minimal. That region is small, so this is evidence, not proof.

## Tools (all in `q61/`, Python with numpy and scipy; run from `q61/`. `../minors2.py` writes its pickle to the current folder; `minortest.py` expects it in `..`)
- `ej.py`: a general "fails EJ" detector for a THM matrix. It takes random small data `b, c, l, u`, builds the
  Chvátal closure as the `{0,½}`-closure (Appa–Kotnyek, valid for THM matrices), enumerating odd sets through a
  basis of the mod-2 kernel. It then compares LP maxima over the closure with integer maxima over a small set of
  objectives. A reported failure is genuine; a pass proves nothing. It catches `A₃` and `A₄` in seconds but rarely
  catches `A₆`.
- `gsearch.py`: the targeted detector used for the searches. It looks for a point `z ∈ (⅓ℤ)ⁿ` or `(½ℤ)ⁿ` where
  every side has slack `1/t` or at least 1, the tight normals are distinct and nonzero mod 2 (Del Pia's Lemma 3.2,
  stated for `1/3`; the same argument gives slack sum `≥ 3/t ≥ 1` for `t = 2`),
  and `z ∉ P_I` (a floating-point LP over the integer points). It finds `A₄`, `A₆`, `A₆⁺` and `A₇`, but not `A₃`.
  `matrix_from_graph` turns a weighted graph (heavy and light edges, the special vertex `o`) into a matrix. It does
  this by writing all edge vectors in the coordinates of a spanning tree that contains every light edge (Del Pia §2,
  §5). Such matrices are THM, by the argument of his Proposition 2.4.
- `drive.py`: random weighted graphs on 5 to 8 vertices with 2 to 4 light edges that do not all share an end. Each
  failing graph is shrunk by deleting and contracting edges while the failure persists, and is then checked for the
  five known minors with an early-exit minor closure (`../minors.py` operations, `../minors2.py` canonical form).
- `split.py`: matrices built the way `A₆` is. Start from a connected graph on 5 vertices, then split two non-`o`
  vertices: each gets a new twin joined by a light edge, and at least 2 of its edges move to the twin.
- `minortest.py`: runs the `gsearch` detector on every proper minor class of `A₆`, `A₆⁺` or `A₇` (the pickles
  written by `../minors2.py`).

## Results
| Run | Size | Outcome |
| --- | --- | --- |
| `drive.py`, 13 runs (some stopped early) | 11 distinct failing graphs after shrinking | every one contains `A₃` as a minor (checked by minor closure) |
| `split.py 5 2`, partial (stopped early) | 18 failing matrices | every one contains `A₃` |
| `minortest.py A6` (control) | 3,364 proper minor classes | none caught failing, consistent with Del Pia's Thm 1.4 (`A₆` is minimal); this only rules out false positives, not how often the detector misses a failure |
| `minortest.py A6p` | 4,850 proper minor classes | none caught failing |
| `minortest.py A7` | 5,146 proper minor classes | none caught failing |

So no proper minor of `A₆⁺` or `A₇` was caught failing EJ. EJ-4 already showed that none of them contains another
known obstruction. Together these support (but do not prove) that `A₆⁺` and `A₇` are minimal obstructions, as the
paper's Question 6.1 implicitly assumes. The detector misses `A₃`-type failures, but `A₃` is not a minor of any of
the three anyway (EJ-4).

## Why it stalled
- The `gsearch` detector is sound but incomplete, and it cannot see `A₃`-type failures (slack-½ patterns whose tight
  normals collide mod 2). The shrinking step therefore stops at graphs that still contain `A₃`.
- Random weighted graphs almost always contain `A₃`. Avoiding `A₃` needs the paper's light-component structure
  (Lemma 4.2: a heavy edge can be halved only inside a light component), which a generator should respect.
- The exhaustive `split.py` space is about 10⁵ matrices per 5-vertex base graph family, at roughly 0.1 to 1 s each
  in Python. Finishing it needs graph-isomorphism pruning or a compiled checker.

## Next steps if resumed
1. A generator that builds only `A₃`-free weighted graphs, by testing for the `K₄`-with-two-disjoint-light-edges
   minor at the graph level with Lemma 4.2's halving rule.
2. A complete EJ test for small THM matrices (vertex enumeration of the `{0,½}`-closure for every data vector in a
   box), to replace the incomplete detector.
3. Finish `split.py` for 5-vertex bases with 2 and 3 splits, and 6-vertex bases with 2 splits, deduplicating by graph
   isomorphism first.

## Lean proof of "no `A₃`/`A₄` minor" (scoped, not attempted)
Two routes, each a multi-day project:
- **Closure certificate.** Matrices as `List (List ℤ)`; an inductive `Minor` (one operation at a time); a list `L` of
  the 3,388 representatives; and, for each representative and each operation (roughly 135,000 cases, an estimate), a certificate
  that the result is a row/column permutation and sign change of some member of `L`. It also needs lemmas that every
  operation commutes with permutations and sign changes, and an invariant that separates `A₃` and `A₄` from the 3 × 3 and 3 × 4
  representatives (192 and 304 classes in the `A₆` closure, from `../minors2.py`). Feasible but large; kernel memory would need about 100 files.
- **Paper's argument (§4).** Formalize weighted-graph encodings, Lemma 4.3 (operations act by deleting, contracting
  and lowering weights), non-graphicness of `A₄`'s matroid, and Proposition 4.6. Conceptually cleaner but needs
  matroid and lattice infrastructure that Mathlib lacks.
