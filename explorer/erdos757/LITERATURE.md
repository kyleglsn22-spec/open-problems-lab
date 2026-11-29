# Erdős #757: literature and outside work (idea seat, 2026-11-29)

Scope: what is already known, inside and outside the published literature, about inequalities of the form
`aτ ≤ bn + cm` for the progression hypergraph of a (4,5)-set, and whether Conjecture A (`9τ ≤ 3n + m`) or
Conjecture B (`11τ ≤ 3n + 2m`) of `IDEAS.md` is already known or refuted. Notation as in `IDEAS.md`: `n` points,
`m` progressions, `τ = n − h`.

Everything below was **read, not re-run**. Outside computer results are reported as their authors state them; this
lab has not audited them. Section 6 lists what was not checked.

## 1. Summary

1. **Conjecture B is not ours.** It is "Conjecture I11" of the public repository `hturcotte1/Erdos-757`
   (note dated 2026-10-17). There it is proved, by a computer-assisted induction, for every linear `F₇`-free
   3-graph with `e(S) ≤ |S| − 2` on at most **27** vertices, hence for every (4,5)-set with at most 27 points.
   In general it is still a conjecture there too.
2. **Conjecture A was not found anywhere.** No source states `9τ ≤ 3n + m`, and none refutes it. It is consistent
   with every outside data point checked here (section 3).
3. **Conjecture A is already settled for `n ≤ 27` except one cell.** For `n ≤ 30`, the only triple `(n, m, τ)`
   with `m ≤ n − 2` that violates A and satisfies B is **`(25, 23, 11)`**. So, given the outside result in item 1,
   A holds for all (4,5)-sets with at most 27 points except possibly a 25-point set with 23 progressions and
   largest Sidon subset 14. The cell `(18, 16, 8)`, listed in `IDEAS.md` as the first open cell, is **closed** by
   two independent outside computations (section 2).
4. **`f(20) = 12` and `f(22) = 13` are not new values.** Both were obtained on 2026-10-17 in `hturcotte1/Erdos-757`
   (certificates L010, L011) and again by Salavatov. Our derivation from Henning–Yeo Theorem 6 alone
   (`17τ ≤ 8n − 8`) is a different and much shorter proof, and a Lean version would still be the first formal one.
5. **A is a theorem for maximum degree 2**, by a published result of Henning and Yeo (section 4). So a smallest
   counterexample has a point on at least 3 progressions.
6. **B implies A whenever `7m ≤ 6n`.** Conjecture A only needs new work for nearly saturated sets,
   `6n/7 < m ≤ n − 2`.

## 2. Outside work on #757

| Source | Date | What it contains |
| --- | --- | --- |
| `github.com/hturcotte1/Erdos-757` (autonomous AI research repo, AI-refereed) | 2026-10-13 to 10-21 | `f(16) = 10`, `f(18) = 11`, `f(20) = 12`, `f(22) = 13`, `f(23) = 14`, `f(27) = 16`. Inequality I11 = our Conjecture B, proved on the abstract class `C` (linear, `F₇`-free, `e(S) ≤ \|S\| − 2`) for `n ≤ 27` (certificates L007–L011, L013, L016). Census of all 2,910 saturated extremal 14-point classes and 54,243 extremal 12-point classes. An independent all-depth proof of `c ≤ 5/9` for the reader family (L015, 2026-10-20). Record sets with 58 and 67 points. Forbidden ordered cores up to 8 points (287 minimal cores). MIT licence. |
| Salavatov, `github.com/fortunto2/erdos-757-sidon45`, Zenodo 10.5281/zenodo.23494596 | 2026-10-20/21 | No (4,5)-set with `(n, h) = (16, ≤9), (18, ≤10), (20, ≤11), (22, ≤12), (23, ≤13)`; every set below 4/7 has at least 25 points. Every 14-point set with `h = 8` has 12 progressions and one of 9 hypergraph types. Note: `results/RESULTS.md` in that repo is the older text ("n = 18 is not settled"); the README (v1.1) reports `n = 18..23` as done. |
| the-omega-institute/trureturing issue 9804 | 2026-09-24 | Refutes an auxiliary "trace" inequality `21τ(K) ≤ 9\|R\| + 5e₂ + 12e₁` with explicit 12-point sets. States a reduction: a smallest counterexample to a ratio bound cannot split into two blocks sharing one point with no progression across. Does not change the bounds. |
| K. Gill, Zenodo 10.5281/zenodo.24521013 | 2026-11-24 | `f(30) = 17` (one extra point on the nested 5/9 family: sizes `12 + 9k`, Sidon number `7 + 5k`). Integer (4,5)-sets of diameter `n^(2+o(1))` with ratio `5/9 + o(1)`. States that the value of `c` is open between 9/17 and 5/9. |
| erdosproblemaday.com, report on #757 and reader submission 7bkzb8 | 2026-08 to 2026-10 | The reader's self-similar family (`c ≤ 5/9`), an explicit 12-point set with `h = 7`, and the finite bound `f(n) ≥ n − ⌊(8n − 6)/17⌋`. |
| Tao's optimisation constants page, constant 5b | checked 2026-11-29 | Still lists `9/17 ≤ C ≤ 4/7`. Exact `f(n)` for `6 ≤ n ≤ 15` and `n = 17, 19, 21`. Lists `n = 16, 18, 20, 22, 23, 25, 30` as searched without a set below 4/7. |
| erdosproblems.com/757 | checked 2026-11-29 | Still lists `9/17 ≤ c ≤ 4/7` (Ma–Tang). |
| lefttosolve2/open-math-agents PR 4917 | 2026-11-27 | A Lean proof of a statement named `erdos_757.variants.lowerBound`, assembled from a reduction to the Gyárfás–Lehel theorem. The exact statement (which constant) was **not** read here; see section 6. |
| TheJustinSunPrize/awards PR 74 | 2026-09-16 | A Lean formalisation of `c ≤ 4/7` (Ma–Tang set), submitted for a prize; the PR is closed. Relevant to our "first formal proof" wording for 4/7. |

No arXiv paper after Ma–Tang (arXiv:2602.23282) that improves either bound was found.

## 3. Where Conjectures A and B stand

**B (= I11).** Stated as a conjecture in `hturcotte1/Erdos-757`, `kb/notes/i11_conjecture.md`. Their evidence and
facts, as stated there:
- Equality cases found: `(3,1,1)`, `(10,7,4)`, `(12,4,4)`, `(13,8,5)`, `(14,12,6)` and disjoint unions.
- Both extra hypotheses matter: a connected linear `F₇`-free 3-graph with `(9, 8, 4)` violates B (it has
  `m > n − 2`), and a linear `(14, 11, 6)` graph containing `F₇` violates it. For `n ≤ 13` and `m ≤ n − 2` the only
  connected linear violator is `F₇` itself.
- Proof method for `n ≤ 27`: "window-cell induction". B at `n − 1` bounds the degrees in a violator at `n`, which
  leaves a small exact enumeration over isomorphism classes (nauty). No realisability test is needed for I11
  itself; realisability was used only for the record cell `(23, 21, 10)` in degree 4.
- The heaviest step they report, the degree-3 case of `(23, 21, 10)`, took about 1.5 CPU-hours at class level.

**A.** Not stated in any source read here. Checks against outside data (arithmetic only):
- Reader family `S_K`: `(n, m, τ) = (11 + 9K, n − 2, 4 + 4K)`, slack `3n + m − 9τ = 6`. Holds.
- Gill's family `(12 + 9k, m, 5 + 4k)`: holds if and only if `m ≥ 9k + 9`, and `m ≤ 9k + 10`. Consistent
  (the progression count was not read from the paper).
- The 58-point and 67-point record sets of `hturcotte1/Erdos-757`: `(58, 55, 25)` and `(67, 64, 29)`, slack 4 each.
- Two disjoint copies of the Ma–Tang set: `(28, 24, 12)`, slack 0 (tight, as expected).
- New exact values: `f(23) = 14`, `f(27) = 16`, `f(30) = 17` all agree with A.

**Cells.** A triple `(n, m, τ)` with `m ≤ n − 2` violates A and satisfies B only at `(25, 23, 11)` for `n ≤ 30`,
then at `(32, 29, 14)`, `(34, 32, 15)`, `(36, 34, 16)`, `(39, 35, 17)` up to 40. Beyond 27 points B itself is
unproved, and the first A-violating cells allowed by Henning–Yeo are `(28, 23, 12)`, `(29, 27, 13)`, `(30, 26, 13)`.

**What a hypothetical `(25, 23, 11)` structure in class `C` looks like** (from B and A below 25 points):
- It is connected. (Two components would each satisfy A, and A is additive.)
- Deleting any point `v` of degree `d` leaves `(24, 23 − d, τ')`. B at 24 points forces `τ' = 10` and `d ≤ 4`.
  So every point lies in a minimum transversal and every point is on at most 4 progressions.
- It is saturated (`m = n − 2`): as a real set, every interior point is the middle of exactly one progression.
- The same deletion argument was the starting point of the outside certificates for `(23, 21, 10)`.

## 4. Published transversal bounds that bear on A

| Result | Statement for 3-uniform `H` | Relation to A (`τ ≤ n/3 + m/9`) |
| --- | --- | --- |
| Tuza 1990; Chvátal–McDiarmid 1992 | `4τ ≤ n + m` | Weaker; tight on non-realisable graphs. |
| Chvátal–McDiarmid 1992 | `6τ ≤ 2n + m`, i.e. `τ ≤ n/3 + m/6` | Same `n` coefficient as A. A is this bound with `m/6` improved to `m/9`. |
| Henning–Yeo, arXiv:1802.01825 | Linear, connected: `4τ ≤ n + m`, equality only for one edge, `F₇` and `F₈` (the affine plane of order 3 minus two points or one point). Introduces the "deficiency" method for the 4-uniform case. | Template for a proof with a list of special pieces. |
| Henning–Yeo, Graphs Combin. 37 (2021) | Linear, `F₇`-free: `17τ ≤ 5n + 3m` (Theorem 6 in our Lean development is the sharper form) | Gives 9/17. Uses only the global edge count, not hereditary sparsity. |
| Henning–Yeo, Electron. J. Combin. 24(2) (2017), P2.50 | Connected, linear, **maximum degree 2**: `18τ ≤ 4n + 4m + 2`, tight for infinite families | **Implies A and B for maximum degree 2.** Since `3m ≤ 2n` here, `4n + 4m + 2 ≤ 6n + 2m`. For B the same computation works for `n ≥ 5`, and a single progression is tight. |

Consequences for a proof of A by smallest counterexample:
- Some point is on at least 3 progressions (last row), and every point is on at most 5 (`IDEAS.md`, card 1).
- Given B, only the range `6n/7 < m ≤ n − 2` matters.
- The abstract violators known so far all break one of three rules: linear, `F₇`-free, `e(S) ≤ |S| − 2`. Through
  24 points (and at 26 and 27) no other rule is needed for A. Whether order or geometry is needed at all is decided
  first at `(25, 23, 11)`.

No published bound of the shape `τ ≤ n/3 + m/9` for any class of 3-uniform hypergraphs was found.

## 5. Suggestions for the burst seats

1. **Counterexample seat.** Drop `(18, 16, 8)`: it is closed twice outside. The informative cell is
   `(25, 23, 11)` in the abstract class `C`. Outcomes: empty (then A holds for all `n ≤ 27` and `f(25) = 15`, which
   would be a new exact value; outside sources list `f(25)` as open), or non-empty (then each structure is either
   realisable, which kills A with a 25-point set below 4/7, or it gives a new forbidden configuration). The
   outside engine is MIT-licensed and already handled 27-vertex cells; reuse or reimplement it rather than
   extending `slack/cell.py`.
2. **Census seat.** With "linear, `F₇`-free, `e(S) ≤ |S| − 2`" imposed, a census of A-violators up to 16 points
   will come back empty (it is implied by the outside result for B). The census is informative only if it drops
   one of the three rules, or goes to 25 points.
3. **Second proof route.** B is the outside conjecture I11; reproving it for `n ≤ 27` is not new. Any proof for all
   `n` of an inequality beating 9/17 is new. The outside notes say hereditary sparsity is the unused hypothesis.
4. **Lean seat.** T6 stands, with the wording "first formal proof" and "short proof from Theorem 6", not "new values".
5. **Proof lead.** Useful fixed points: A holds for maximum degree 2; a smallest counterexample has maximum degree
   3, 4 or 5; only `m > 6n/7` matters given B.

## 6. Not checked

- No outside computation was re-run. The I11 certificates are AI-written and AI-refereed; the Salavatov and
  Turcotte results agree with each other at `n = 16, 18, 20, 22, 23`, which is the only independent confirmation.
- The exact statement proved in lefttosolve2/open-math-agents PR 4917 (whether it is `c > 1/2` or `9/17`).
- Gill's paper beyond its first two pages; MathSciNet/zbMATH (no access); the erdosproblems.com forum thread
  (the problem page shows no proof claims).
- The full text of Henning–Yeo's 2017 paper; the bound is quoted from its abstract.
