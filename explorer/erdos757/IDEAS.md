# Erdős #757: idea cards (idea-seat pass, 2026-11-28)

Goal of the pass: new angles on the upper bound `c ≤ 5/9`, after the gadget searches (`gadgets/`) and the
hypergraph-first search (`hyper/`) found nothing below 5/9. Everything here is either a small checked fact, a
**conjecture** (clearly marked), or a task. Nothing here is a new bound on `c`.

> **Update 2026-11-29 (literature pass, see `LITERATURE.md`).** Three statements below are superseded:
> - `f(20) = 12` and `f(22) = 13` are **not new values**: both appear in `hturcotte1/Erdos-757` (2026-10-17) and in
>   Salavatov's v1.1. The short derivation from Theorem 6 here is still a different proof.
> - Conjecture B is the outside conjecture "I11", proved there on the abstract class (linear, `F₇`-free,
>   `e(S) ≤ |S| − 2`) for `n ≤ 27` (outside, computer-assisted, not audited by this lab).
> - The cell `(18, 16, 8)` is closed outside. Given those results, Conjecture A holds for `n ≤ 27` except for the
>   single cell **`(25, 23, 11)`**, which is now the first open cell. Task T3 should start there.

Notation. `A` is a (4,5)-set with `n` points and `m` three-term progressions; `h` is its largest Sidon subset and
`τ = n − h` (the fewest points that meet every progression). Known: `m ≤ n − 2`, and Henning–Yeo Theorem 6
(`Lab/HenningYeo/Theorem6.lean`) gives `17τ ≤ 4n + 4m + (number of isolated progressions)`.

## What this pass established

1. **A slightly sharper finite bound, and two exact values** (both values were found earlier outside, by
   hturcotte1/Erdos-757 and Salavatov; the short proof below is ours, and it is now in Lean as claim 757-5). Using Theorem 6 directly instead of Theorem 7:
   `17τ ≤ 8n − 8` for every (4,5)-set with `n ≥ 4`. Proof: let `i` be the number of isolated progressions.
   If `i = 0`, Theorem 6 and `m ≤ n − 2` give `17τ ≤ 4n + 4(n − 2)`. If `i ≥ 1`, remove the isolated progressions:
   the rest has `n' = n − 3i` points, and `τ` is additive, so for `n' ≥ 2` we get
   `17τ ≤ 17i + 8n' − 8 = 8n − 8 − 7i`. If `n' ≤ 1` then `τ = i ≤ n/3`, which is enough for `i ≥ 2`, and `i = 1`
   means `n ≤ 4`, where `τ = 1` is fine. So `f(n) ≥ n − ⌊(8n − 8)/17⌋`, one better than the usual
   `n − ⌊(8n − 6)/17⌋` when `n ≡ 3` or `5 (mod 17)`. With separated unions of known sets
   (`f(a + b) ≤ f(a) + f(b)`): **`f(20) = 12` and `f(22) = 13`**. Upper bounds: `f(20) ≤ f(14) + f(3) + f(3) = 8 + 2 + 2`
   (Ma–Tang set and two progressions) and `f(22) ≤ f(10) + f(12) = 6 + 7` (the 10-point record set and a
   12-point set with 10 progressions). Both sizes are listed as undetermined on Tao's constant 5b
   page. Paper argument plus known sets; Lean proof: claim 757-5 (`Lab/Erdos757/ExactValues.lean`).
2. **No (4,5)-set with fewer than 29 points has ratio below 5/9.** Below 5/9 means `9τ ≥ 4n + 1`, and with
   `17τ ≤ 8n − 8` the first sizes that allow it are `(n, h) = (29, 16), (31, 17), (33, 18), (35, 19)`, each with
   `m = n − 2`. Brute force on small sets cannot beat 5/9.
3. **Two gluing tests, both negative** (`slack/glue_edge.py`, `slack/glue23.py`; see cards 1 and 2).

## Card 1 (main): the 5/9 inequality. Maybe the upper bound cannot be beaten

**Conjecture A.** Every (4,5)-set satisfies `9τ ≤ 3n + m`, that is, `h ≥ (6n − m)/9`.

With `m ≤ n − 2` this gives `h ≥ (5n + 2)/9`, so together with our `c ≤ 5/9` it would give **`c = 5/9` exactly**.

Why believe it (evidence, not proof):
- It is **tight** on all ten known 14-point record sets (`n = 14, m = 12, τ = 6`: `54 = 54`) and tight per period on
  the 5/9 chain (each copy adds 9 points, 9 progressions, `τ + 4`: `36 = 36`). Among inequalities `aτ ≤ bn + cm`
  that are compatible with both families and give 5/9, it is the unique one that is tight on both.
- For `n ≤ 15` it follows from Henning–Yeo. (A and B are additive over components and hold for an isolated
  progression, `9 ≤ 10` and `11 ≤ 11`, so the isolated-progression term of Theorem 6 can be dropped.) At `n = 16` it differs from Henning–Yeo in exactly one cell,
  `(n, m, τ) = (16, 14, 7)`, and that cell was shown impossible by Salavatov (Zenodo 10.5281/zenodo.23494596).
  So Conjecture A holds for `n ≤ 17`, given Salavatov's computation (an outside computer result that this lab
  has not audited).
- It agrees with every known exact value of `f` (n ≤ 17, 19, 20, 21, 22, 24, 26, 28).
- It predicts the two-block test below would fail, and it did.

First open cells (allowed by Henning–Yeo, forbidden by Conjecture A):
`(18, 16, 8)`, `(23, 20, 10)`, `(25, 22, 11)`, `(25, 23, 11)`, `(27, 24, 12)`, `(27, 25, 12)`.
`(18, 16, 8)` is Salavatov's open case `(n, h) = (18, 10)` (his estimate: about 300 core-hours).

What a proof would need: more than "linear and F₇-free". The two abstract 16-vertex hypergraphs that survive
Salavatov's enumeration violate A and are excluded only because they contain 7 points with 6 progressions. So the
class must at least include **hereditary sparsity** (every `k ≥ 2` points carry at most `k − 2` progressions).
A counterexample with the fewest points is constrained: every point lies in a minimum transversal, and every
point lies in at most 5 progressions (delete the point and apply A to the rest).

Tasks: T1 (falsify by search), T2 (census of abstract violators), T5 (proof scouting). Kill rule: any (4,5)-set with
`9τ > 3n + m`, re-verified by the Auditor, kills Conjecture A and becomes the seed for card 3.

## Card 2: the 6/11 inequality, and the cell that separates the two pictures

**Conjecture B.** Every (4,5)-set satisfies `11τ ≤ 3n + 2m`.

It is tight on a single progression `(3, 1, 1)`, on the 10-point record set `(10, 7, 4)` and on the 14-point record
sets `(14, 12, 6)`, which are collinear. It is stronger than Henning–Yeo when `m > 0.7n`, weaker than Conjecture A
when `m > 6n/7`, and by itself gives `c ≥ 6/11 ≈ 0.5455` (the proved bound is `9/17 ≈ 0.5294`). It also holds for
`n ≤ 17` for the same reasons as A (again given Salavatov's computation).

Why it matters for the upper bound: B says where a set below 5/9 could live.
- If B is true, a set below 5/9 needs at least **47 points**, and a chain below 5/9 needs a period `p` with
  `τ`-gain `t` and `5p − 11t ∈ {0, 1}` at the smallest sizes: `(p, t) = (11, 5)` or `(20, 9)`. The 5/9 chain is
  `(9, 4)` with `5p − 11t = 1`. The single-gadget searches covered `p = 10, 11, 12` only for one self-similar gadget.
- The cell **`(25, 23, 11)`** (25 points, largest Sidon subset 14) is allowed by B and forbidden by A. It is the
  smallest place where the "6/11 picture" and the "5/9 picture" disagree.

Tests run in this pass (cheap, done):
- `slack/glue_edge.py`: glue two of the ten known 14-point blocks along a shared progression (all 15,840 ways).
  A valid gluing with `τ = 11` would be a `(25, 23, 11)` set. **None**: abstractly `τ ≤ 10` every time. Reason:
  in every block, every progression has a minimum transversal that meets it twice.
- `slack/glue23.py`: glue a 14-point block and a 12-point block (`m = 10, τ = 5`) along a progression, aiming at
  `(23, 21, 10)`, a 23-point set below 4/7 (allowed by both conjectures). One representative per hash class (39,758 classes) from a
  15-minute partial enumeration of the 12-point structures; a hash collision could hide a structure, so this is a
  sample, not a complete check. **None** reaches `τ = 10`.

So the obvious ways of building tight sets from known tight blocks fail. Task T3 attacks `(25, 23, 11)` and
`(23, 21, 10)` directly.

## Card 3: alternating chains of two different gadgets

The gadget searches used one gadget `O` and the chain `O, φ(O), φ²(O), …`. They were exhaustive for 12 points and
found nothing with 13 or 14 (bounded potentials). **Chains that alternate two different gadgets `A, B, A, B, …` were
never searched**, and they are not covered by the single-gadget results: the growth rate is a max-plus eigenvalue,
which is not additive. `λ(W_A ⊗ W_B)` can be smaller than `λ(W_A) + λ(W_B)` when the boundary states that are good
for `A` are bad for `B`.

Targets below 5/9, all within reach of the exact solver because each gadget stays small:
`(|A|, |B|, G) = (12, 12, 11)` and `(11, 13, 11)` give 11/20 = 0.55; `(13, 13, 12)` gives 6/11.
(`G` = allowed growth of the Sidon number per `A, B` pair.) These are the smallest periods a two-gadget alternation can reach (20 and 22); the smallest period Conjecture B
allows at all is 11, which a single 13-point gadget would give and which the earlier search did not find. Conjecture A says all three are impossible. Either outcome is informative.

Tool: `gadgets/ord_pair.py` (written in this pass; same SAT + exact-geometry method as `ord.py`, with two gadgets
and two potentials). Self-test `python3 ord_pair.py selftest` rediscovers the 5/9 gadget pair in about 6 seconds.
Pilot: one `(12, 12)` port pair takes about 30 seconds; there are 4,095 port pairs (about 35 core-hours).
Pilot logs (`logs/pair-12-12-11-pilot-*.log`, shards 0 and 97 of 200 with a 120-second limit): 41 port pairs,
all UNSAT.
A `FOUND` line is only a candidate: the chain must still be checked for relations across copies (as in
`gadgets/five_ninths_all_k.py`), and the Auditor re-checks every find.

**Cutting the search down (2026-11-29, `gadgets/pair_filter.py` v2).** Mirror symmetry makes some port pairs
redundant. Reversing A's port order while replacing B by its mirror image gives literally the same point set:
(pa, pb) -> (swap(pa), r(pb)). The same holds for (r(pa), swap(pb)). Their composition is the whole-line reflection.
This group has order 4, or 8 when the two gadgets have the same size. One pair per orbit is kept.
(pa, pb) -> (r(pa), r(pb)) is not used, because nothing proves it preserves the answer. v1 used it, and the PR 143
audit caught that.

Result: (11, 13, 11) goes from 7,920 pairs to 1,938 open orbits (62 are already UNSAT in #85's shard 0).
(12, 12, 11) has 306 open orbits left after #84 shards 0 and 1 and the pilots.

The cheap lower-bound cycle test in the same script removes nothing at these sizes. The per-entry minima of W are
too weak.

Timing for (11, 13): about 300 s per orbit with CaDiCaL. Glucose with a 900 s limit timed out on 2 of 2 cold
pairs, so run with time limit 0 (CaDiCaL, no limit). That puts the full (11, 13) class at about 160 core-hours.
Command: `python3 ord_pair.py 11 13 11 0 SHARD NSHARDS 6 --pairs results/pairs-11-13-11.json`.

**(11, 13, 11) helper chunks (2026-11-29).** `results/chunks-11-13-11.json` is a frozen copy of the 1,938 open
representatives; never regenerate it, because shard numbers refer to its exact order. It is cut into 216 shards of
about 9 orbits each, run as 54 chunks of 4 shards (chunk C = shards 4C to 4C + 3). Each shard is resumable with
`--log`: if the machine restarts, run the same command again and it skips pairs already settled in the log.
Result: (12, 12, 11) is closed. All 1,050 orbits are UNSAT (#84, #144).

**(13, 13, 12) helper chunks, T4c (2026-11-29).** `pair_filter.py 13 13 12 6` gives 12,100 port pairs and 1,555 orbit
representatives (the cycle test removes none). `results/chunks-13-13-12.json` is a frozen copy; never regenerate it.
Timing shard: 4 orbits (shards 0, 400, 800, 1200 of 1555) took 95 to 238 s each with CaDiCaL and no limit, all UNSAT,
so the mean is about 155 s per orbit and the class is about 67 core-hours. Cut into 128 strided shards (about 12 orbits each), run
as 32 chunks of 4 shards (issues #507 to #538, parent #506).
Command: `python3 ord_pair.py 13 13 12 0 SHARD 128 6 --pairs results/chunks-13-13-12.json --log ../logs/pair-13-13-12-orbits-shardSHARDof128.log`.

Tasks: T4a–T4c. Kill rule: all port pairs UNSAT for `(12, 12, 11)` and `(11, 13, 11)` with potentials up to 6, and
again with the full potential range, closes the class for period 20.

## Card 4: what every proof attempt needs first: the forbidden configurations

Conjecture A is false for abstract hypergraphs, so a proof must use configurations that cannot occur in a real set.
Known ones: two progressions sharing two points, a point that is the middle of two progressions, F₇, and any `k`
points with more than `k − 2` progressions. **Census task (T2):** list every abstract ordered progression structure
on up to 15 or 16 points that satisfies those four rules and still violates A (or B). Each one must be
non-realisable for a new reason; the minimal sub-configurations are the lemmas a Henning–Yeo-style proof would
need. If one of them turns out to be realisable, Conjecture A is dead and we have a new construction.

## Rejected in this pass (for the graveyard)

| Idea | Why it fails |
| --- | --- |
| Product sets `A·B` or `A ⊗ B` of two (4,5)-sets | Bilinearity makes `(mid_A, mid_B)` the middle of two progressions (a forbidden parallelogram). Repairing it deletes more progressions than the `m ≤ n − 2` budget can spare. |
| Sets with a translation symmetry, lattice-periodic patterns | Any two points and their translates form a parallelogram. Only scaling symmetries survive, which is the chain class already. |
| Two scaling symmetries at once (a 2-dimensional self-similar pattern) | The two scalings commute, and `(1 + λ)(1 + μ)` expands in two ways, which is again a parallelogram. No sign that non-tree-like patterns help: every extremal example so far is a tree-like gluing of small blocks. |
| Brute-force search for a small set below 5/9 | Impossible below 29 points (fact 2), and below 47 points if Conjecture B holds. |
| Gluing two known 14-point blocks along a progression | Tested, all 15,840 gluings: `τ ≤ 10` (card 2). |
| Gluing a known 14-point block to a 12-point block along a progression | Tested on a partial sample (39,758 hash classes of 12-point structures): none reaches `τ = 10` (card 2). Not exhaustive. |

## Tasks (proposed for QUEUE.md, in this order; parent issue #82)

| ID | Task | Size | Done when |
| --- | --- | --- | --- |
| T4a (#83, #84) | `ord_pair.py 12 12 11`, 8 shards | about 4.5 core-hours per shard | log per shard: counts of UNSAT / TIMEOUT / FOUND |
| T4b (#85) | `ord_pair.py 11 13 11`: timing shard first (the 13-point side is slower) | unknown until timed | same |
| T1 (#86) | Falsify Conjectures A and B by annealing: `slack/anneal_slack.py n 200000 seed 10` for n = 18 to 30 (minimises `3n + m − 9τ`) | 1 to 3 hours per size | JSON log per size; a `HIT` line (negative slack) goes straight to the Auditor |
| T2 | Census of abstract violators of A and B up to 15 points (card 4) | needs a faster version of `slack/cell.py` first (builder task) | list of structures with the reason each is not realisable |
| T3 | Exact cell search for `(18, 16, 8)`, then `(23, 21, 10)` and `(25, 23, 11)`, using the minimal-counterexample properties from card 1 as extra constraints | large; `slack/cell.py` is a correct but slow prototype (13 points: 8 minutes; 16 points: not finished in 25 minutes) | UNSAT with logs, or an explicit set |
| T4c | `ord_pair.py 13 13 12` | only if T4a and T4b finish in reasonable time | same as T4a |
| T5 | Proof scouting for Conjecture A: which reductions of `Lab/HenningYeo` survive with weights (3, 1, 9)? | thinking task, not a search | a short note listing the reductions that work and the first that fails |
| T6 | Lean: `17τ ≤ 8n − 8` from `theorem6`, hence `f(20) ≥ 12`, `f(22) ≥ 13`, with the two explicit sets | easy slot | Lean file, no `sorry`, audited |

## Files added in this pass

- `slack/blocks.py`: the ten known 14-point blocks, re-checked on import.
- `slack/glue_edge.py`, `slack/glue23.py`, `slack/enum12.py`: the two gluing tests.
- `slack/cell.py`: exact search for a (4,5)-set with given `(n, m, τ)` (prototype; known-answer checks: finds
  `(12, 10, 5)` and `(14, 12, 6)` sets, proves `(13, 11, 6)` impossible).
- `slack/anneal_slack.py`: annealing falsifier for Conjectures A and B (task T1; has a self-test).
- `gadgets/ord_pair.py`: two-gadget chain search (card 3).

Python dependencies: `python-sat`, `ortools`.
