# Erdős #757, third route: left and right trees (notes, 2026-11-29)

Burst seat "third route to Conjecture A" (`9τ ≤ 3n + m`). The goal was a route that is not smallest-counterexample
deletion (proof lead, `../README.md`) and not Henning–Yeo reweighting (seat 2, `../seat2-perturbed-hy.md`):
a global, constructive upper bound on `τ` that uses the order of the real line. **Nothing here proves Conjecture A.**
The note records one exact observation and several negative results, so that nobody repeats these routes.

Everything is computed by `tree_check.py` (self-test: `python3 tree_check.py selftest`, needs `python-sat`,
`networkx`). Data: our ten 14-point blocks (`../../slack/blocks.py`), the reader 5/9 family (rebuilt in the script),
and two public files from `github.com/hturcotte1/Erdos-757` (MIT licence, not audited by this lab):
`data/census_n14_m12_classes.jsonl.gz` (the 2,910 saturated extremal 14-point classes) and
`experiments/20261014-0020-lp-fit/dataset.jsonl.gz` (1,333,217 realisable (4,5)-set hypergraphs with `n ≤ 20`,
including random saturated sets). Logs: `logs/census-2910.json`, `logs/lpfit-dataset-step3.json`.

## 1. Set-up: the middle map and two forests

In a (4,5)-set every progression has a unique middle `j`, with ends `l(j) < j < r(j)`, and every point is the middle
of at most one progression. So `τ` is the domination number of a digraph: a set `T` is a transversal if and only if
every middle `j` has `j ∈ T`, `l(j) ∈ T` or `r(j) ∈ T`.

- `G_L` is the graph with edges `{l(j), j}`, one per progression. Orienting `l(j) → j`, every vertex has in-degree at
  most 1 and arcs go up, so `G_L` is a forest (for a saturated set, a spanning tree of all points but the largest).
  The same holds for `G_R`, with edges `{j, r(j)}`. This is the Gyárfás–Lehel argument as used in
  `hturcotte1/Erdos-757` (`kb/notes/gl_tight_structure.md`); it is not new.
- A vertex cover of `G_L` meets every progression. For forests the vertex cover number equals the matching number
  `ν`, so **`τ ≤ ν(G_L)` and `τ ≤ ν(G_R)`**. Both are computable in linear time.

## 2. Observation: one tree is exact on every known extremal set

| Data | Rows | Result |
| --- | --- | --- |
| Our ten 14-point blocks (MT, S1–S9) | 10 | `τ = ν(G_L) = ν(G_R) = 6` |
| Outside census of saturated extremal 14-point classes | 2,910 | `τ = ν(G_L) = ν(G_R) = 6` in every class |
| Reader 5/9 family `S_K`, `K = 0..7` (`n = 11 + 9K` up to 74) | 8 | `τ = ν(G_L) = 4 + 4K`; `ν(G_R)` is larger (up to `τ + 4`) |
| Outside record sets for `n = 8, 10, 11, 12` (three sets) and `14`, and C001–C005 (15, 15, 65, 58, 67 points) | 12 | `τ = min(ν(G_L), ν(G_R))` |
| Outside dataset, rows with `m ≥ n − 3` and A-slack `3n + m − 9τ ≤ 3` (step 3 sample) | 769 | `τ = min(ν(G_L), ν(G_R))` in every row |

For the even 14-point census this follows from the outside "balance" lemma (the smaller colour class of the tree
has `k − 1 = τ` points). For the 5/9 family (odd `n`, ratio `4/9`, colour classes near `n/2`) we have not seen it stated. The self-test covers
the blocks and `S_0, …, S_5`; the rows for `S_6`, `S_7`, the outside records and C001–C005 were computed separately with
the same functions (`edges_of`, `row`) on the sets in the outside repo's `data/` and `results/claims/` files.

How the gap grows with slack (same sample, rows with `m ≥ n − 3`; gap = `min(ν(G_L), ν(G_R)) − τ`):

| A-slack | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | ≥ 12 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| gap 0 | 16 | 390 | 363 | 39 | 380 | 979 | 493 | 96 | 274 | 412 | 455 | 1,617 |
| gap 1 | | | | 1 | 24 | 88 | 108 | 45 | 165 | 527 | 712 | 7,817 |
| gap ≥ 2 | | | | | | | | | | 1 | 6 | 4,622 |

**Observation T (heuristic, `n ≤ 20` data only).** If the A-slack is at most 3, then
`τ = min(ν(G_L), ν(G_R))`: some minimum transversal uses only "left" (or only "right") covering.

## 3. Negative results: no tree or fixed-rule bound proves A

Each rule below gives a transversal, hence an upper bound `B ≥ τ`. Rows counted: `m ≥ n − 3`, step-3 sample of the
outside dataset (19,630 rows; the census rows are in `logs/census-2910.json`).

| Bound `B` | Rows with `9B > 3n + m` | Worst gap `B − τ` | Exact on the 2,910 census classes? |
| --- | --- | --- | --- |
| `min(ν(G_L), ν(G_R))` | 861 | 4 | yes |
| Cut trees: `min_k ν`(left edges of middles `≤ k` ∪ right edges of middles `> k`) | 77 | 3 | yes |
| Right-to-left scan: if the progression of `j` is not yet hit, add `l(j)` | 1,106 | 4 | yes |
| Left-to-right scan: add `r(j)` | 1,131 | 4 | yes |
| Each middle picks the end of larger degree (ties left), then exact vertex cover | 605 | 3 | no (45 classes off by 1) |
| Same, ties right | 638 | 3 | no (50 classes off by 1) |

Smallest failure of the tree bound: a random saturated 20-point set with `τ = 7` and `ν(G_L) = ν(G_R) = 9`
(budget `(3·20 + 18)/9 = 8.67`). The failures are random sets far from tight (A-slack 4 or more): the trees lose
up to 3 or 4 against `τ`, while the A budget has only `slack/9` to spare. So **a proof cannot use a single tree, a
cut, a scan, or a local left/right rule**. In non-tight sets the optimal transversals genuinely mix left and right
covering, and an argument has to see that.

## 4. Negative result: the fractional relaxation is far too weak

The fractional transversal number `τ*` (LP relaxation) is about `m/3` on the sets that matter:
`τ* ∈ {4.5, …, 4.667}` on a 10% sample of the census (`τ = 6`), and `τ* = 3.2, 6.14, 9.14, 12.14, 15.14, 18.14` on
`S_0, …, S_5` (`τ = 4, 8, …, 24`). So `τ/τ* → 4/3` along the 5/9 family. LP duality only bounds `τ*`, which is a lower
bound for `τ`. An LP-based proof of an upper bound has to round, and a rounding that loses at most a factor 4/3
uniformly would beat the general linear-hypergraph bounds by a wide margin. The idea list of the outside repo
marks "fractional relaxations" as untested; this result settles it in the negative for the plain relaxation.

## 5. What this suggests for the proof

- Near tightness, one forest carries a minimum transversal. Tight configurations are "left-coverable": there is an
  optimal `T` that is a vertex cover of `G_L`, which is a tree matching problem (leaf stripping). A smallest
  counterexample to A has slack below 0, so Observation T, if it could be proved, would turn A for such sets into a
  statement about matchings in one increasing tree. Proving Observation T looks as hard as A itself; it is
  recorded as a structural hint, not as a plan.
- Any constructive argument must be exact on all 2,910 census classes, and simple order-based rules already are
  (both scans, the cut trees). Since they fail only on non-tight sets, a two-regime proof (exact structure near
  tightness, slack absorption elsewhere) is the shape the data point to.

## Reproduce

```
pip install python-sat networkx
python3 tree_check.py selftest
python3 tree_check.py summary PATH/TO/census_n14_m12_classes.jsonl.gz 1 > logs/census-2910.json
python3 tree_check.py summary PATH/TO/dataset.jsonl.gz 3 > logs/lpfit-dataset-step3.json
```
The two summaries take about a minute each on one core. The `τ*` values in section 4 came from a scipy HiGHS LP
(not in the script; they are context, not a claim).
