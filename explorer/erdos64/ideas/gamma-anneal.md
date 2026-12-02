# Idea card: a local search for dense power-of-2-cycle-free 2-degenerate graphs (Conjecture Γ)

**Status: evidence only. Γ is not proved or refuted here.** Task #4018.

## What was done
`gamma/gamma_anneal.c` searches for 2-degenerate graphs on `h` vertices with no cycle of length 4, 8, 16, 32
(and 64 when `h ≥ 64`) and many edges. Move: delete a vertex, then re-insert it as a *last* vertex joined to at most two
others (this keeps the graph 2-degenerate). A pair `(a, b)` is allowed only if G − v has no simple a–b path of length
2, 6, 14, 30 (62); the path search is exact but capped, and hitting the cap rejects the pair, so every accepted graph
is safe. At `h = 12` it finds `e = 17`, the exact optimum from `gamma_density.c` (`s(12) = 7`).

Every graph below was re-checked from scratch with `gamma/verify_gamma.py` (exact cycle enumeration, plus a
2-degeneracy peel). Edge lists are in `gamma/results/anneal_h*.txt`. Runs: 100–150 s, one seed each, one core.

| h | edges found | e / h | deficiency 2h − e |
| --- | --- | --- | --- |
| 12 (exact, `gamma_density`) | 17 | 1.42 | 7 |
| 16 | 23 | 1.44 | 9 |
| 20 | 29 | 1.45 | 11 |
| 24 | 35 | 1.46 | 13 |
| 30 | 43 | 1.43 | 17 |
| 36 | 50 | 1.39 | 22 |
| 40 | 54 | 1.35 | 26 |

## How to read it
- These are lower bounds on the true maximum `e(h)`. No run came near `e = 2h − o(h)`, but the search is plainly
  weaker at larger `h` (e / h drops from 1.46 to 1.35 as `h` goes 24 → 40 with the same time budget), so this does
  **not** discriminate between "Γ true" and "Γ false". A flat or rising e / h would have suggested a counterexample
  family; the data are consistent with `e ≈ 1.45 h` for `h ≤ 30` and say nothing beyond that.
- The 16- and 32-cycle bans only start to bind at `h ≥ 16` and `h ≥ 32`. In the range tested, the 4- and 8-cycle
  bans still dominate, as the README warned.

## Concrete first step for the next seat
Replace random re-insertion by an exact or SAT-based completion (fix a good 20–24 vertex core, then ask a SAT solver
for the best 2-degenerate extension with forbidden cycle lengths as constraints), and run at `h = 32..40`, where the
32-cycle ban first matters. A construction with e / h above 1.5 that survives `h ≥ 33` would be the first sign against Γ.
