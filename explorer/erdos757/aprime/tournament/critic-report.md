# Critic report: idea tournament, Erdős #757 (A′ / T*), 2026-12-03

Status: **unaudited**. Written by the critic seat, blind to which seat wrote which proposal. IDs X1..X9 and F1
refer to `packet-anonymised.md`. Scripts and logs named below are in `critic-work/`. Everything marked "ran" used
the critic's own code (`clib.py`: linearity, F₇, Q8, count-matroid rank, circuit test, branch-and-bound τ), not
the seats' code. Cross-checks: τ by brute force, F₇/Q8 by a brute-force sub-configuration search, and the repo's
own `has_f7_q8` / `linear` (text-extracted from `conjb_caseA_anneal.py`).

## Summary table

Scores are novelty / soundness after attack / actionability, each 0–3.

| ID | Wall | Novelty class | Verdict | Scores | One-line reason |
|---|---|---|---|---|---|
| X1 | global (Δ ≤ 3) | VARIANT (`STARS.md` §5 lone edges, CO-OPT) | **WOUNDED** | 1 / 1 / 0 | T\*-PM is false as stated (9-point tree, every I has δ = 2). NW survives to 15 points. |
| X2 | global | NEW | **SURVIVES** | 3 / 2 / 1 | Hand lemmas check; 174,340 adversarial weight tests found no violation. Blind to Q8/F₇ by the seat's own data. |
| X3 | 3 | NEW | **KILLED** | 2 / 0 / 1 | CONF is false at v = 11 (5 configurations) and v = 13 (4). The cover reduction itself is correct. |
| X4 | global | NEW (def = 1 case is Conjecture B / case (A) restated) | **SURVIVES** | 2 / 2 / 2 | No violation after a hard attack. Four new equality cases at 13 points. "Closes wall 3" is circular. |
| X5 | global | NEW observation | **KILLED** (conjecture) | 2 / 1 / 0 | TERN-TIGHT fails on 14 leafless slack-1 classes at 12 points. Facts T1–T3 stand. |
| X6 | global | NEW | **SURVIVES** (lightly tested) | 3 / 1 / 1 | Not attacked by computation. Conditional on X2, no mechanism, and its systems are feasible on all data. |
| X7 | 3 | VARIANT (LOC on another slice; CROWD = GCOUNT without maximality) | **WOUNDED** | 2 / 1 / 1 | SLICE-1 is false (explicit F₇/Q8-free 20-point circuits). SLICE-0 and Lemma CROWD survive. |
| X8 | 3 | VARIANT (`case-a-new-ideas.md` Proposal 1) | **WOUNDED** | 1 / 1 / 1 | The CROWD budget overshoots 2j on plain random circuits for j ≤ 2; the measured margin is not adversarially robust. |
| X9 | 1 | VARIANT (`ATOM3.md` §11 cut picture + Lemma 0) | **SURVIVES** | 2 / 2 / 2 | Lemma PATCH is correct (one small gap). PATCH-HT5 passed 256 further 21-point configurations. |
| F1 | 3 | NEW finding against `CASEA.md` §3.3 | **SURVIVES** (confirmed) | 2 / 3 / 2 | All five circuits re-verified: LOC(1,1) is false at 38 and 56 points. |

## What was run versus only read

- **Ran:** X4's 9-point circuit and equality; X3's 27-point cover and a census-style test of CONF; an adversary for
  A′_ext (edge additions, annealing, gluing); F1 on all five circuits; SLICE-0/SLICE-1 exhaustively on all 224
  extremal circuits plus an adversary; the CROWD budget on real circuits; PATCH-HT5 on unreached 21-point classes;
  NW to 15 points; random-weight tests of WA′; TERN-TIGHT with the leafless split.
- **Hand-checked:** X3's reduction, X7's Lemma CROWD, X9's Lemma PATCH and tight-set calculus, X2's W0 / W-CUTV /
  W-BRIDGE, X4's Henning–Yeo arithmetic, X6's HT5 frequency table (consistency only), X8's reduction.
- **Only read, not re-run:** every seat's LP results (WA′ column generation, Fact M, `hered.py`), X3's completion
  data, X5's cokernel/torsion data, X9's 19-point data, X6's shape-(α) table, and all 29-point slice samples.
- **Not done:** the Henning–Yeo bound was checked against the lab's `LITERATURE.md` only, not the paper.
- **Wasted run:** the first A′_ext annealing run collapsed to the empty graph; it was redone with m ≥ n forced.

---

## X3: CONF (9τ ≤ 4v for cubic F₇/Q8-free configurations): KILLED

**Novelty.** NEW. No cover, regular completion or (v₃) statement appears in `CASEA.md`, `NEGATIVE.md` or the
hardcore notes.

**Correctness of the reduction.** Correct, and simpler than stated. Every point of F₇ and of Q8 has degree ≥ 2 in
the copy. A connecting edge {d, d′, d″} in a copy would force one further copy-edge at each of its three points,
lying in three different copies of Z, so pairwise disjoint. F₇ (7 points) and Q8 (8 points) have no three pairwise
disjoint edges. The arithmetic 27τ(Z) ≤ 4(27k + 6) ⇒ τ(Z) ≤ 4k is right.

**Falsification (ran, `conf_census.py`, `verify11.py`).** The seat named this census as its cheapest test and did
not run it. The critic sampled random cubic linear 3-graphs and de-duplicated by an invariant. The class counts
match the known census: 3, 10, 31 at v = 9, 10, 11; 226 of 229 at v = 12; 2,031 of 2,036 at v = 13.

- v = 11: five F₇/Q8-free connected 11₃ configurations have τ = 5 > 44/9. One witness:
  `(0,1,5) (0,6,9) (0,7,8) (1,2,9) (1,4,6) (2,3,4) (2,5,7) (3,5,8) (3,6,10) (4,8,10) (7,9,10)`.
  Checked: 3-regular, linear, no 4-point transversal among all C(11,4) sets, F₇/Q8-free by three independent tests.
- v = 13: four configurations have τ = 6 > 52/9, e.g.
  `(0,1,7) (0,5,9) (0,6,8) (1,2,11) (1,3,10) (2,3,7) (2,4,10) (3,4,5) (4,9,12) (5,8,12) (6,7,9) (6,11,12) (8,10,11)`.
- The sharp 27-point cover is confirmed: 27 points, 27 edges, 3-regular, linear, F₇/Q8-free, τ = 12.

**What survives.** The weakened form CONF₂, 9τ ≤ 4v + 2, still gives case (A) through the cover
(27τ(Z) ≤ 108k + 26 ⇒ τ(Z) ≤ 4k). It has equality at the four 13₃ configurations. No violation found at v ≤ 15
(v = 14: 16,865 sampled classes; v = 15: 18,744, none with τ = 7). CONF₂ coincides with X4's A′_ext whenever the
rank is v − 2, so it is not an independent route.

**Usefulness.** As the seat says, CONF is at least as hard as (A). With the clean constant gone, the "complete
small census" advantage is the only thing left.

## X4: A′_ext (9τ ≤ 3n + 2m − r): SURVIVES

**Novelty.** NEW as a uniform statement. No rank term or edge-addition-closed class appears in the repo or notes
(the nearest is I11, 11τ ≤ 3n + 2m, in `STRUCTURE.md`). At def = 1 it is exactly Conjecture B's sparsity case and
exactly "case (A) is empty", as the seat admits.

**Correctness.**
- The 9-point circuit is confirmed: linear, F₇/Q8-free, a circuit of rank 7, near-cubic, τ = 4 (brute force), so
  3n + m − 9τ = −1 and 3n + 2m − r − 9τ = 0.
- The Henning–Yeo step is right: 9(5n + 3m)/17 ≤ 2n + 2m iff 11n ≤ 7m. The bound 17τ ≤ 5n + 3m for F₇-free linear
  3-graphs is as quoted in the lab's `LITERATURE.md`.
- The one-point gluing claim is right given the statement on smaller pieces.

**Falsification (ran).** The key lever: once the rank is saturated (r = n − 2), every added edge costs 2. So a web
with ext-slack s is refuted by j addable triples that no minimum transversal meets together, with 2j < 9 − s.
`addedges.py` searches this exhaustively (all minimum transversals, all jointly linear triples, F₇/Q8 checked on
the result).
- All cubic F₇/Q8-free classes at v = 9–13 with up to 4 added edges: no violation.
- The nine blocks plus up to 4 edges, all 297 Q8/F₇-free near-tight classes on ≤ 12 points, and 906 classes at
  15–17 points with up to 3 edges (`add_nt.py`): no violation. The other 6,378 classes at 15–17 points hit the
  time cap.
- 4-regular samples at 12 and 15 points: ext-slack ≥ 4.
- Annealing over all linear F₇/Q8-free 3-graphs with m ≥ n (`anneal_ext.py`, 5 minutes each at n = 13, 15, 16):
  best value 0 at n = 13; the n = 15 and 16 runs were weak (−6, −7) and say little.
- Switch-gluing two extremal cubic configurations (`glue.py`) would give ext-slack −2 if some edge had a point c in
  no minimum transversal together with another point of that edge. No such edge exists in the nine extremal
  11₃ / 13₃ configurations, and every edge of them is critical.

**New fact.** The four 13₃ configurations with τ = 6 have rank 11, so 9τ = 54 = 39 + 26 − 11: equality at def = 2.
Equality cases now exist at def = 0 (blocks), 1 (9-point circuit) and 2 (13 points). Any T\*-style equality list
for A′_ext must include them.

**Usefulness.** "Closes wall 3 if true" is circular: on a case-(A) circuit the statement is the thing to be proved.
The real content is the class closed under edge addition, which removes the sparsity exit that `ATOM3.md` §13.2
says blocks deletion proofs. That is a programme, not a step: every lemma of the README would need redoing with a
longer equality list. A day's work could usefully settle whether Lemma T3 and MERGE3 go through with the weight-2
edge.

## X7: SLICE: WOUNDED (SLICE-1 killed)

**Novelty.** VARIANT of LOC (`CASEA.md` §3.2) on the slice |I| = k + 1. CROWD is GCOUNT (§3.6) without maximality,
as the seat says. The slice itself and Sumner's theorem are not in the notes.

**Lemma CROWD.** The proof is correct, checked line by line (point-disjoint components, σ_K + η_K = 6 + 3ex − d_K,
Σσ_K ≤ 3|S|, Tutte–Berge). Three defects in the consequences:
- "|S| ≤ 2k − 3" should be |S| ≤ 2h − 3 = 2k − 1.
- "at most |S| odd components with η_K ≤ 3 − d_K" needs the 3ex(K) term (non-crowded means σ_K ≥ 3).
- "Crowded components are tight or nearly tight sets" is not shown. Crowded only means at most two incidences with
  S-edges; ex(K) can be anything the 6h budget allows.

**SLICE-1 is false (ran, `slice.py`, `vslice.py`).** An adversary (degree-preserving point swaps, keeping "linear,
F₇/Q8-free, circuit") found 4,269 distinct 20-point circuits with stuck slice sets in two 270-second runs. One
witness with τ = 8 = 4k:

`(0,4,12) (0,5,13) (0,6,11) (1,7,16) (1,10,14) (1,15,18) (2,3,14) (2,4,6) (3,9,10) (3,15,17) (4,5,16) (5,11,12) (6,16,19) (7,9,18) (7,12,19) (8,9,14) (8,10,15) (8,17,18) (11,13,19)`

- Doors 2, 13, 17; every other point has degree 3; linear; F₇/Q8-free by three tests; sparsity checked on all 2²⁰
  point subsets (no proper subset violates it).
- I = {4, 7, 14} has δ = 2 and all 14 single swaps leave δ = 2. I = {4, 11, 14} likewise (16 swaps).
- The seat's own `val` gives the same values.

So the seat's reading "F₇-freeness is visibly used: SLICE-1 fails on no F₇/Q8-free circuit" came from
non-adversarial samples.

**SLICE-0 survives.** On all 224 extremal circuits (the seat did 120 for the swap test) every circuit has a perfect
(k + 1)-set, and there are 0 stuck sets there. The adversary drove the fraction of perfect slice sets from 0.87 to
0.390 and stopped at exactly that value in five runs, never 0.

**Usefulness.** With SLICE-1 gone the proposal is "existence plus a counting lemma", the same position as LOC with
COUNT/GCOUNT. The missing exchange step is still missing, and now cannot be a single swap.

## X8: first moment on sparse hubs: WOUNDED

**Novelty.** VARIANT of the idea seat's first-moment proposal, as stated.

**Correctness.** The reduction (E[δ] < 2j + 2 suffices) and "δ ≤ number of point-disjoint crowded odd pieces" are
right. Slip: the large-piece count is about 9k/L or 6k/L, not k/L, so the target is (2ε − 9/L)k.

**Attack (ran, `crowd.py`).** With a random-order rule on the ten 38-point random circuits, the mean number of
point-disjoint crowded single R-edges is 2.03 at j = 0 (budget 0), 4.82 at j = 1 (budget 2) and 5.44 at j = 2
(budget 4). Size-1 pieces alone exceed the budget, while the true mean δ is 0.04, 0.56, 1.96. At j = 3 (budget 6)
the count was 3.11, but only 9 of 600 samples reached that size, which is the near-maximal regime already covered
by prior art. The measured margin is also soft: on the extremal 20-point circuits the critic's sampler gives
P(δ > 2j) = 0.107 at j = 0 and 0.057 at j = 1, and the SLICE adversary reaches 61% bad sets at j = 0.

**What survives.** The observation that val has room at densities above 1/9. The proof route through the CROWD
count does not, without a rule for which crowded pieces are really unmatched.

## X9: PATCH: SURVIVES

**Novelty.** VARIANT. `ATOM3.md` §11 (addendum) and `NEGATIVE.md` §6 have the cut picture; the self-covering patch
and the reading through Lemma 0 are new.

**Lemma PATCH.** Correct. Checked: τ(M) ≤ τ(Z) + |I|; the slack inequality; strictness would give s(Z) ≤ −8; min
transversals of Z extend; τ(W) = τ(Z) + 2 follows from Fact 1 of §10 and the "no two x's" half; s(W) = s(Z) − 1.
- Gap: Z may be disconnected, so "W is a block and |Z| = 10" should read "the component of W carrying the gadget
  is a block; other components of Z are whole blocks".
- The lemma gives only half of "Z is an HT5 web" (the seat tests the other half as data, and does not need it).
- The "flat calculus" is right but trivial: every 2-set and every edge is tight, so it is supermodularity of e[·].
  "Get b in" versus "get x1 in" for the 19-point shape are equivalent statements, not progress.
- Unverified: that the remainder ("block plus an equality patch with |Y| ≥ 15") is the Lemma BLOW situation.

**Falsification (ran, `patch21.py`).** A cheap patch off the five points exists iff some I has
9|I| ≤ 3|Y| + e(Y) for Y = (points all of whose edges meet I) minus the five. That tests *any* patch, not only the
complement of the tight set. On classes 13,001–14,429 of `cell_21_19_9_D5.txt` (not reached by the seat): 128
classes carry 256 HT5 configurations, and all 256 have a cheap patch, always (9, 9, 4). Three other ranges (classes
1–702, 18,001–19,234, 22,001–22,661) contain no HT5 configuration. Together with the seat's 116, that is 372 of
1,088.

**A caution on the "kernel" notion (ran, `kernels.py`).** Without the five-point exclusion a cheap patch always
exists trivially: Y = V and I = a minimum transversal, since 9τ ≤ 3n + m. All 1,136 slack-1 classes in the
catalogue up to 19 points pass for that reason or a similar one. So "patch-free" only has content relative to the
five points, and all the evidence so far is one family: a 12-point kernel with a (7, 6, 3) or (9, 9, 4) patch.

**Usefulness.** This is the one proposal that changes what the HT5″ seat has to prove: a statement about M alone,
true in the non-sparse examples, so deletion and induction are allowed. The risk is that PATCH-HT5 is a
classification of slack-1 webs, the kind of statement `NEGATIVE.md` §1 (T\*1) warns about. It differs by allowing
patches, which is exactly how the 21-point slack-1 atom escapes (its 7-point piece is a cheap patch:
I = {16, 17, 18}, 3·7 + 7 = 28 ≥ 27).

## F1: LOC(1,1) is false from 38 points: SURVIVES (confirmed)

**Ran (`f1.py`).** For the printed circuit, the other two in `sat38.txt` and both in `sat56.txt`: linear,
F₇/Q8-free, circuit, 3 doors, I maximal among degree-3 points, val(I) = k − 1 (3 and 5), and no improving move in
the full (1,1) neighbourhood. τ = 14, 14, 13 and 20, 20 as stated. (2,0) moves improve in each (19 and 27 pairs).
The critic's matching code is a bitmask DP, independent of the seat's blossom.

**Novelty.** NEW against the table in `CASEA.md` §3.3 ("LOC(1,1) bad: 0" at 38 points on 10 random circuits) and
against §3.6's reading "dropping one hub is the move that matters". `CASEA.md` already has the failure at 11 points
and says 2-for-2 may be needed, so LOC(2,2) is untouched.

**Usefulness.** It tells the case-(A) work that R1 plus one swap cannot close the window, and it gives the profile
where that fails (h = 2.5k, all-loner, hub types as listed).

## X2: WA′: SURVIVES

**Novelty.** NEW. "Fractional" appears in the notes only as the uniform 1/3 cover in the Duh–Fürer comparison.

**Correctness.** The three equivalent forms are right. W0's inequality is right (each neighbour loses exactly one
degree, by linearity). W-CUTV and W-BRIDGE are right as couplings. The case where the bridge's three points fall in
three different components is not written out; it works because the three caps sum to more than 1.

**Falsification (ran, `misc.py`).** A different method from the seat's LP: hill-climbing integer weights against an
exact weighted-transversal search on 510 classes (all Q8/F₇-free near-tight classes on ≤ 14 points plus a sample at
17–19). 174,340 weight vectors, least margin 0 (a block with unit weights), no violation. The LP and Fact M were
not re-run.

**Usefulness.** It implies A′ only, not T\*, and the lab's lemmas lean on "only blocks are tight". By the seat's own
data it holds on the tight Q8 classes and on all 240 HT5 extensions, so it cannot see either hypothesis. The leaf
and 2-edge-cut cases have no proof. A sound, well-supported target, with no next step inside a day.

## X6: TRANSFER: SURVIVES (lightly tested)

**Novelty.** NEW.

**Correctness.** The deduction of Fact M\* from TRANSFER is right. The HT5 table is internally consistent
(probabilities sum to 1, E[#k] = 33/27, E|S| = τ(M) + 8/27, total τ(M) + 2) and is forced once the gadget's option
list is granted; that list was not audited against `ATOM3.md` §9. The shape-(α) table was not checked.

**Attack.** None by computation. It is a conjecture about all linear 3-graphs with hereditary A′, tested to 11
points, with no proposed mechanism. Since a 9-point circuit already violates A′, the class is barely larger than C
at these sizes, so the 22,933 "outside C" classes are weaker evidence than the count suggests.

**Usefulness.** Low. The seat reports its frequency systems are feasible on every data configuration.

## X1: NW / T\*-PM: WOUNDED

**Novelty.** VARIANT of `STARS.md` §5 ("lone edges") and CO-OPT.

**T\*-PM is false as stated (ran and by hand).** The tree `(0,1,2) (0,3,4) (1,5,6) (2,7,8)` is a connected
non-block member of Q with Δ = 2. It has no degree-3 point, so I = ∅ is the only choice, the intersection graph is
K₁,₃ and δ = 2. No I with δ ≤ 1 exists (n = 9, m = 4, τ = 3, slack 4).

**NW survives.** Re-run on all Δ ≤ 3 Q8/F₇-free near-tight classes up to 15 points (237 classes): least δ among
optimal I is 0 for m even and 1 for m odd, matching the seat's counts cell by cell.

**Usefulness.** NW is a regularity statement at slack ≤ 2 and bounds nothing. It does not reach degree 4, where 7
of the 9 blocks live.

## X5: ternary structure: KILLED (TERN-TIGHT)

**Novelty.** NEW observation; the README has only the Möbius–Kantor remark.

**Correctness.** T1 is right. One trap: the constant colouring gives the bound τ(H) trivially, so the conjecture
only has content for non-constant colourings. T2 agrees with README Lemma 13. T3's "7 of 9 blocks are
F₃-deficient" is confirmed; the torsion values were not re-run.

**TERN-TIGHT is false (ran, `misc.py`).** At (12,10,5), 146 classes have no degree-1 point; 14 of them have best
non-constant bound τ + 1. Example (τ = 5, full F₃-rank, six non-constant colourings, best bound 6):
`(0,1,2) (0,3,6) (1,4,7) (2,5,8) (3,10,11) (4,9,10) (5,9,11) (6,7,10) (6,8,11) (7,8,9)`.
All 20 failures (6 with a leaf, 14 without) have full F₃-rank, which reproduces the seat's "20 of 219".

**What survives.** The cokernel as a cheap invariant. No route.

---

## Ranking of survivors

1. **X9** (PATCH): proved lemma, deletion-friendly target, passed a new test.
2. **X4** (A′_ext): survived the hardest attack, with a new equality list; a programme, not a step.
3. **F1**: a confirmed fact that redirects case (A).
4. **X2** (WA′): sound and new, no step.
5. **X7 remainder** (SLICE-0 + CROWD).
6. **X6** (TRANSFER).
7. **X1 remainder** (NW).
8. **X8**.

## Best next step for the proof seat

Take **X9**. First task, exactly:

1. Audit Lemma PATCH (ten lines), with the disconnected-Z case fixed.
2. Run `critic-work/patch21.py` over all 25,589 classes of `cell_21_19_9_D5.txt`. It tests for any cheap patch
   disjoint from the five points. The rate was about 1,400 classes per 280 s per core in the dense part of the
   file, so roughly 1.5 core-hours. One configuration with no patch refutes PATCH-HT5.
3. Then test it off the one family seen so far. Build HT5 webs at 23–28 points (for example a 12-point kernel
   glued to slack-7 or slack-8 pieces across 3 edges, `joba_k2.py` style) and run the same patch test. All current
   evidence is a 12-point kernel plus a (7, 6, 3) or (9, 9, 4) patch.

Keep A′_ext (X4) as the parallel statement for case (A) and Conjecture B, with the 13-point equality cases added.

## Overlaps between seats

- No two seats proposed the same idea.
- **s2's X3/X4 and s3's X7/X8** aim at the same inequality for case (A) (9τ ≤ 4n on near-cubic circuits) by
  different means. X3's repaired form is the cubic case of X4.
- **s1's killed "RB" and s2's X5** are both 3-colourings scored by monochromatic versus rainbow edges; both died.
- **s3's X1 (NW) and s1's Fact M / X6** are both "minimum transversals are evenly spread" statements; neither
  bounds τ.
- Within seats: X2 and X6 are one idea (s1); X7, X8, X1 and F1 share the star account and CROWD (s3); X3 and X4
  share the 9-point circuit (s2).

Time spent (minutes): 55
