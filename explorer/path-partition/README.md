# Gyárfás's path-partition conjecture: a smaller four-colour counterexample

Hard-slot work, 2026-11-29. Source: Liu and Wu, arXiv:2611.06362 (4 Nov 2026).

Gyárfás (1989) conjectured that in every `r`-edge-colouring of `K_n`, the vertices can be partitioned into at most `r`
monochromatic paths. The conjecture is known to hold for `r = 2, 3`. Li and Wang (arXiv:2608.09895) disproved it for
large `r`. Liu and Wu disproved it for `r = 4`: for every `n ≥ 118` they give a 4-colouring of `K_n` that needs 5 paths.

**Result (Lean-checked, `Lab/PathPartition/FourColour.lean`): for every `n ≥ 64` there is a 4-colouring of `K_n` in
which no 4 monochromatic paths partition the vertices.** This uses the same base colouring as Liu–Wu, with different
class sizes and inside colours. The smallest `n` for which `p_path(4) > 4` is witnessed is now at most 64, down from 118.

## Construction
The base is `K₉` on `A, …, I`, coloured by the four parallel classes of the affine plane `AG(2,3)`, exactly as in
Liu–Wu §2.1 (colour 1: `ABC, DEF, GHI`; colour 2: `ADG, BEH, CFI`; colour 3: `AEI, BFG, CDH`; colour 4:
`AFH, BDI, CEG`). Replace vertex `X` by a class `V_X`. Colour edges between classes by the base edge, and edges
inside `V_X` by the colour below.

| Class | A | B | C | D | E | F | G | H | I |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| size | 4 | 17 + w + e | 4 | 1 | 1 | 4 | 1 | 22 + w | 10 |
| inside colour | 1 | 1 | 2 | 3 | 4 | 2 | 2 | 3 | 4 |

The total is `n = 64 + 2w + e` with `w ≥ 0` and `e ∈ {0, 1}`. Liu–Wu use sizes `4+s, 32+w, 17, 1, 1, 4, 1, 35+w, 23+w`
with inside colours `3, 2, 1, 3, 3, 3, 3, 3, 4`.

## Why it works
1. A colour-`c` path stays inside the blow-up of one colour-`c` triangle (Liu–Wu Claim 2.3).
2. Liu–Wu inequality (1): if class `X` has inside colour different from `c`, a colour-`c` path has at most
   (number of its vertices outside `X`) + 1 vertices in `X`.
3. For blow-ups (complete multipartite graphs with some parts made cliques), 1 and 2 are also sufficient for a
   path to exist (checked by brute force in `hamtest.py`; the Lean proof does not need this direction). So whether `k` paths suffice is exactly an integer
   program (`pp.py`).
4. For the family above, the linear relaxation is already infeasible for every choice of path types. The Lean
   proof uses one Farkas certificate per type pattern: 1,820 patterns, each at most 10 constraints, every
   coefficient 1 (`certgen.py`).

## Search
- `pp.py`: exact check by integer programming (scipy HiGHS). It reproduces Liu–Wu (118 works, and removing a vertex from
  any class of size above 1 breaks it).
- `brute.py`: cross-check of the checker against an exhaustive path-partition search on blow-ups with `n ≤ 15`.
  It agrees on 300 + 24 random instances, though all of them need only 3 paths. `hamtest.py` checks the
  Hamiltonian-path criterion on 3,000 random multipartite graphs.
- `search.py`: local search from Liu–Wu. It reaches 80, then 64.
- `orbits.py` + `sweep.py`: all 682 inside-colour patterns up to the 432 symmetries of the colouring, with local
  search on the sizes for each. The best is 64, found for several patterns (`logs/sweep.log`).
- `search0.py`: the same, allowing empty classes (sub-colourings of `AG(2,3)`). Nothing below 64.
- `gen.py`: other base colourings, i.e. every 4-colouring of `K_7` and `K_8` in which each colour class is a
  disjoint union of cliques (`enumcl.py`), with random blow-up search. No 7-vertex base gave any 5-path example
  (`logs/g7.log`). The 8-vertex run was partial (about 250 of 840 bases), with none found.
- `famcheck.py`: the family above is LP-infeasible for `w ≤ 200`. The Lean proof covers all `w`.

## Open
- Is 64 optimal for blow-ups of `AG(2,3)`? Local search says yes heuristically, but there is no proof.
- What is the true smallest `n` with a 4-colouring of `K_n` needing 5 paths? There is no lower bound beyond small
  cases.
- The bipartite statement is now PP-2 below (48 instead of 60).

# Bipartite version: 8 paths on `K_{n,n}` for every `n ≥ 48` (PP-2)

Pokrovskiy conjectured that every `r`-edge-colouring of `K_{n,n}` has a vertex partition into at most `2r - 1`
monochromatic paths. Liu–Wu (Theorem 1.2) disproved this for `r = 4` on every `K_{n,n}` with `n ≥ 60`.

**Result (Lean-checked, `Lab/PathPartition/Bipartite.lean`, `four_colours_eight_paths`): for every `n ≥ 48` there is
a 4-colouring of `K_{n,n}` in which no 7 monochromatic paths partition the vertices.**

## Construction
`n = 48 + 4u + r`, `0 ≤ r ≤ 3`. Left side: classes `V₀, V₁, V₂, V₃` of sizes `2u + 29`, `2u + 17 + r`, `1`, `1`.
Each right vertex has a type `(a, b, e)`: it sees `V₀` in colour `a`, `V₁` in colour `b ≠ a`, and `V₂`, `V₃` in the
other two colours, in increasing order (`e = 0`) or decreasing order (`e = 1`). For each of the 12 pairs `(a, b)`:
one vertex of type `(a, b, 1)` and three of type `(a, b, 0)`; the pairs `(0,1), (1,2), (2,3), (3,0)` get `u` more
vertices of type `(a, b, 0)`, and the first `r` of them one more again.

## Why it works (Liu–Wu's argument, with one change)
Liu–Wu put 5 vertices on each pair `(a, b)`, all of one type. Their proof shows that the 7 paths must be 3 paths at
`V₀`, 2 at `V₁` and one each at `V₂`, `V₃`, and that some pair `(a, b)` can only be covered by the two short paths at
`V₂` and `V₃`, which have room for 4 right vertices. We split each pair into two types that see `V₂` and `V₃` in
swapped colours. A path through `V₂` or `V₃` has a single colour, so it can only take vertices of one of the two types,
at most 2. Three vertices of one type plus one of the other cannot be covered: either both short paths take the same
type and the other type is missed, or each type gets at most 2. So 4 vertices per pair suffice instead of 5, and the
right side shrinks from 60 to 48. The left side then still has room: `V₀` needs `> 2(13 + u + 1)` vertices and `V₁`
`> 13 + u + 1`.

## Checks and search
- `bipartite/bprelax.py`: an integer program for the fewest monochromatic paths in a blow-up of a 4-coloured
  complete bipartite graph. It is a valid lower bound for every blow-up, and exact when every colour component is
  complete bipartite (true here). `bipartite/brute.py` compares it with exhaustive search on 400 random small
  blow-ups (all 223 exact cases agree).
- `bipartite/fam.py`: the family needs exactly 8 paths for every `n = 48 .. 71`; Liu–Wu's construction at 60 also
  gives 8. Removing one left and one right vertex from the 48-vertex example (any choice) gives 7.
- An exploratory local search from Liu–Wu's construction (script not kept) reached 55 before this family was found. Local search started at 48
  (about 25 minutes on two cores) found nothing smaller.
- Within this proof pattern 48 is the least possible: each of the 12 pairs `(a, b)` can be the uncovered one, and each
  needs at least 4 vertices (with 2 + 2 the two short paths cover it). Going lower needs a different pattern.

## Helper searches (`hunt.py`)
`python3 hunt.py selftest` checks the known answers (PP-1 needs 5 and is tight; Liu–Wu 118 needs 5; Liu–Wu 60 and
PP-2 48 need 8; PP-2 minus any vertex pair needs 7). The modes `kn-split`, `bip-below` and `k8` are the searches cut
into QUEUE.md tasks; each writes one JSON line per seed or base and resumes from its log.
- `knrelax.py`: the `K_n` analogue of `bprelax.py` for any base colouring (not only clique bases): per colour
  component and per set of classes that is independent in that colour, (vertices in the set) ≤ (other vertices) +
  (number of paths). A valid lower bound for every blow-up; exact for clique bases such as `AG(2,3)`.
