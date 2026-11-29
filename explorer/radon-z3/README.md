# Integer Radon number of Z³: an 11-point Radon-free set?

A finite set `X` of integer points is **Radon-free** if there is no way to split it into two parts `A`, `B` whose
convex hulls share an integer point. The integer Radon number `r(Z^d)` is the least `N` such that every `N`
integer points in `Z^d` have such a split. Only `r(Z²) = 6` is known. For three dimensions
`11 ≤ r(Z³) ≤ 17` (Onn 1991; Bezdek–Blokhuis, Discrete Comput. Geom. 30 (2003) 181–184).

**Target:** an 11-point Radon-free set in `Z³`, which would prove `r(Z³) ≥ 12`. (Also open: 21 points in `Z⁴`.)

**Prior search:** RadonBench (Xu, De Loera, Fang, Lu, Xu; arXiv 2610.33259, Nov 2026) ran exhaustive extension,
greedy local search, PatternBoost, AlphaZero and AlphaEvolve-style search. Best 11-point sets had exactly one bad
lattice point; none reached zero. Their searches were in fixed boxes (see the paper for the domains).

## Checker (`radon.py`)
Exact integer arithmetic. By Carathéodory, a lattice point `p` is an integral Radon point of `X` iff there are two
**disjoint** subsets `S, T ⊆ X`, each of size at most 4, with `p` in both hulls. The checker lists, for every lattice
point of the bounding box, the non-degenerate simplices (point, segment, triangle, tetrahedron) of `X` containing it,
and asks whether two of them are disjoint. A point of `X` inside the hull of the others counts as a Radon point, so
score 0 also forces convex position.

## Search (`search.py`)
Simulated annealing on the score (number of integral Radon points), moves are ±1 steps and random relocations.
`L` = number of adjacent lattice planes allowed (`z ∈ [0, L−1]`), or `0` for a free box `[0, B]³`.
- With `L = 2` annealing finds a 10-point Radon-free set within a minute (the self-test does this). It cannot reach
  11, since one lattice plane holds at most 5 Radon-free points (`r(Z²) = 6`).
- So the chunks use `L = 3`, `L = 4` and free boxes, with `B = 6, 8, 10`: 18 chunks of 12 seeds × 7 minutes.

```
python3 -I search.py selftest
python3 -I search.py chunk --chunk K --out logs/chunk_K.jsonl     # K = 0..17, resumable, one core, ≈ 85 min
```
A line starting `FOUND` is a hit: post it in the issue straight away. The Auditor re-checks every hit with an
independent checker before anyone calls it a result.

## Status (2026-11-29)
Tools written and self-tested; no 11-point set found yet.
