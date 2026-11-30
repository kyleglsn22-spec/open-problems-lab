# G256-1: Graffiti.pc Conjecture 256 (total domination) is false

**Status:** Lean-checked (`Lab/Graffiti256/Main.lean`), standard axioms only.

## Statement

E. DeLaViña, *Written on the Wall II* (conjectures of Graffiti.pc), Conjecture 256, generated
23 February 2007 and still listed as open in the 2026 archive:

> If G is a simple connected graph, then γₜ(G) ≥ 2·|N(A)| / max{|N(e)| : e an edge of G}, where A
> is the set of vertices of minimum degree.

Here γₜ is the total domination number, N(S) the open neighbourhood of a set and N(e) = N(x) ∪ N(y)
for e = xy.

## Counterexample (not ours)

T. Newton, *Minimum-order counterexamples to Graffiti.pc Conjecture 256 and sharp bounds for total
domination*, zenodo 10.5281/zenodo.24427698 (21 November 2026, unrefereed, LLM-assisted per its
acknowledgements), Theorem 1. G* is the 11-cycle x₀…x₁₀ plus a path u–w–v with w ~ x₀,
u ~ x₁…x₅, v ~ x₆…x₁₀ (14 vertices, 24 edges). Then δ = 3, N(A) = V (|N(A)| = 14), the largest
edge neighbourhood has 9 vertices (edge uw), and {u, w, v} is a total dominating set, so
γₜ = 3 and 3 · 9 = 27 < 28. Newton also proves (by hand) that 14 is the minimum order.

## What Lean checks

* `Conjecture256`: the statement over all connected graphs on `Fin n`, in ℚ with the literal
  division.
* `not_graffiti256`: G* is connected, `minDegree = 3`, `|N(A)| = 14`, `max |N(e)| ≤ 9`
  (and positive), `γₜ ≤ 3`.
* `not_graffiti256_noEndpoints`: same with N(e) minus its endpoints (max 7). The closed reading
  N[x] ∪ N[y] equals the open one for an edge, so all three readings fail.
* `Gs_no_two`: no two vertices totally dominate G* (so γₜ = 3 exactly; not needed).

Independent check: `explorer/graffiti256/check.py` (plain Python, exhaustive γₜ).

## Novelty

We found no earlier formal check (not in google-deepmind/formal-conjectures' Written on the Wall
II files, as of 2026-11-30). The counterexample and the minimum-order result are Newton's.
