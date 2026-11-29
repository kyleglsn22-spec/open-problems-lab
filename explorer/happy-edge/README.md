# Happy Edge Conjecture: looking for a convex counterexample below 30 points

Hard-slot attempt, 2026-11-29. Source: arXiv:2611.05300. The Happy Edge Conjecture says that between two plane
spanning trees on a point set, some shortest flip sequence never removes an edge the two trees share (a "happy"
edge). The paper disproves it with a counterexample on **30 points in convex position** (flip distance 19, but 20 if
happy edges must stay) and one on 16 points in general position, and checks the conjecture up to 10 convex points.
So the smallest convex counterexample has between 11 and 30 points.

Result: **nothing below 30 found.** The gadget analysis below suggests that 30 is the smallest size for
counterexamples built the way the paper builds them. This is evidence only, not a proof that 30 is minimal.

## Tools
- `flip.cpp`: exact flip distance between two plane spanning trees on points in convex position. It uses iterative
  deepening with the lower bound "number of target edges still missing" and a transposition table.
  Input: `n L mode`, then the `n-1` edges of `T_I`, then the `n-1` edges of `T_F`. Mode 0 allows any flip; mode 1
  never removes a happy edge. It prints, for each budget, `FOUND` or `none`, and prints the flip path once one is
  found. `python3 inst30.py 19 0 | ./flip` reproduces the paper's example.
- `flip2.cpp`: adds modes 2 and 3, read with an extra input line naming one happy edge `uv` that may be removed.
  In mode 2, any added non-target edge must touch the last vertex. In mode 3, any added non-target edge must cross `uv`.
- `flipb.cpp`: batch version of `flip2.cpp`. It reads many instances and prints one number each: the distance found
  within the budget, or -1.
- Other scripts are the search drivers named in the table below. `pt.py`, `search3.py` and `mix.py` hold shared helpers.
- `gad.py`: crossing test, enumeration of non-crossing spanning trees, and a wrapper around `./flip`.

Build: `g++ -O2 -o flip flip.cpp` (likewise for `flip2` and `flipb`).

## Checks against the paper
- `inst30.py | flip`: d = 19 (no sequence of 18 flips), and with happy edges kept d = 20 (none of 19 flips; 62M
  search nodes).
- `path.py` prints an optimal 19-flip path, on the same instance rebuilt from the gadget `G7` by `mix.py`. Its labels differ from `inst30.py` (this run took about 10 minutes; `inst30.py | ./flip` itself finds a different optimal path). How it works:
  - The happy chord `uv = 0-15` is removed first, by flipping it to the target edge `15-16`.
  - Two **cross** edges, `4-26` and `11-19`, each cross `uv`. Each is used as a temporary ("parking") edge, and
    each serves one gadget on each side of `uv`.
  - At the end, `uv` is flipped back in by removing `0-1`.
  - Count: 16 missing target edges + 2 shared parkings + 1 for re-adding `uv` gives 19. Keeping `uv` costs
    16 + 4 parkings = 20.

## Gadget model
A "gadget" is a group of `m` consecutive points with ends `L` and `R`, and two trees `S_I` on `{L} ∪ group` and
`S_F` on `group ∪ {R}`. In isolation (with `LR` happy), the gadget needs one parking flip. Gadget enumeration (`g6.py`) uses a budget of 3 extra flips, so a gadget that needs more than 3 parkings on its own is left out (none is expected to help). A half is two gadgets
between `u` and `v` that cannot share their parking. A counterexample of the paper's type needs two cross parkings,
each saving one flip, against the one flip lost by re-adding `uv`. So it needs **four gadgets** (two per side), and
`n = 2 + (sum of the four group sizes)`. The paper uses four copies of one size-7 gadget `G7`.

Pairwise sharing test (`compat.py`, batched in `g6.py`): put gadget `A` alone on one side of `uv` and gadget `B`
alone on the other. Allow `uv` to be removed, but allow non-target edges only if they cross `uv` (`flip2`/`flipb`
mode 3). Ask whether the distance is (missing edges) + 2, i.e. one cross parking served both gadgets. The test
returns yes for `G7` with `G7`.

## Searches (all negative)
| Search | Size | Result |
| --- | --- | --- |
| gadgets with group size ≤ 4 | | 4 gadgets of size 4; no half needing 2 parkings |
| `halves.py` + `p11.py`: 11-point halves (groups 4 + 5) paired into 20-point instances | n = 20 | 320 halves; every half with itself in 4 orientations, plus about 3,000 cross pairs: none |
| `same.py 5`: four copies of one size-5 gadget | n = 22 | 249 gadgets, 40 good halves, 4 orientations: none |
| `mix2.py self`: half = `G7` + size-5 gadget, paired with its own swap | n = 26 | 269 halves: none |
| `g6.py m`: every gadget of size m, sharing with `G7` and with itself | m = 5, 6, 7 | 249 / 11,709 / 504,705 gadgets. Sharing ones: 0 / 0 / 24 |
| `g67.py`: every size-6 gadget against the 24 sharing size-7 gadgets | | 0 |
| `g66run.py 0.05`: random 5% of ordered pairs of the 8,025 "outward-parkable" size-6 gadgets | about 3.2M pairs | 0 |

Within this model, a smaller counterexample would need a gadget of size ≤ 6 that can share a cross parking. None
shares with any size-7 gadget that shares, and none in the 5% sample shares with another size-6 gadget. So
four-gadget constructions of the paper's type seem to need groups of size 7, i.e. 30 points.

Not covered: gadgets that overlap or share points, other mechanisms (more than one happy edge removed, or parking
patterns that are not pairwise), the remaining 95% of size-6 pairs, and exhaustive search for n ≥ 11 (out of reach:
the 30-point check alone takes minutes per instance).

Parked.
