# Critic report: idea tournament on "no box-free 20-cube" (cap 19), 2026-12-03

Status: **unaudited**. Written by the critic seat, blind to which seat wrote which proposal. IDs Y1..Y13 refer to
`packet-anonymised.md`; seats are s1, s2, s3 there. The critic's check scripts are in `critic-work/`.

## Summary table

Scores are novelty / soundness after attack / actionability, each 0–3.

| ID | Wall | Novelty class | Verdict | Scores | One-line reason |
| --- | --- | --- | --- | --- | --- |
| Y9 | 3 | NEW | SURVIVES | 3 / 3 / 2 | "No box-free 20-cube with all slots ≥ 95" holds up: identities checked by algebra and numerically, 68-type table and certificate re-derived independently in exact integers. The critic believes it. |
| Y5 | 2 | VARIANT (stability/README.md, BF-9 Lemmas 2–5) | SURVIVES | 2 / 3 / 2 | BF-9 extends to ≥ 94: hand cases check line by line; both enumerations re-implemented from scratch give 0 and 1296 (all AG(2,4) minus two points), same as the seat. 93 example verified. |
| Y3 | 2 | VARIANT (same) | SURVIVES (subsumed by Y5) | 1 / 3 / 1 | Same statement as Y5 with the last case left open; the two seats agree on every case and on the three row profiles. |
| Y2 | 3 | NEW (best known N in upper/README.md was 48, 54 with a slot pinned) | SURVIVES ((a), (b)); (c), (d) open | 3 / 3 / 3 | N = 80 stack verified from scratch (0 boxes, slots 92,96,92,96,92,92, S₃ = 560); lemma (b) is correct; Conjecture A survived a new test on 344 stacks with genuinely different parallelisms. |
| Y7 | 1 | NEW hand reductions, VARIANT method | SURVIVES, and now RESOLVED by hand | 2 / 2 / 1 | The claim "no Z₅-invariant Case II stack" is true by a five-line parity argument (below); the SAT scan is not needed. One stated sub-claim is unjustified. |
| Y10 | 3 | NEW (duality), RE-FIND for (iii) | SURVIVES (statements); Conjecture C untestable as stated | 2 / 2 / 1 | Duality and fibre shapes verified; the "needs 22 vertices" heuristic has a 13-vertex escape; no test run on C. |
| Y6 | 3 | NEW, same idea as Y10 (i)–(ii) | SURVIVES (tautology plus BF-9) | 1 / 3 / 1 | Correct; its one "bite" (not all anti-flags) is subsumed by Y9. |
| Y13 | 1, 2 | VARIANT (parity fact in stability/README.md) | SURVIVES as a toolkit | 1 / 2 / 1 | Counts check; its own test needs PySAT; the stand-in run was inconclusive. One number ("399 vs 400") could not be reproduced. |
| Y12 | 1 | VARIANT (case2.py, README "custom search") | WOUNDED | 1 / 2 / 1 | R1–R4 are right; the q = 4 domain size is understated by three orders (1.6e10 per full row, not 1e4–1e7), and the naive row-wise tree is astronomically large. q = 3 calibration looks fine for full rows. |
| Y1 | 3 | RE-FIND of Y9's (I1), (I2) across seats; conjecture NEW | WOUNDED | 1 / 2 / 0 | Lemmas (A)–(D) correct; the headline conjecture (cube fully balanced) cannot follow from the named ingredients: unbalanced row profiles pass its own cheapest test. |
| Y11 | 3 | NEW | WOUNDED | 2 / 1 / 1 | The inequality (sum of Ψ ≥ 21360) is correct; the conjecture κ ≤ 5 is false (87-one witness, X = 48 > 45; zero matrix 800 > 480). |
| Y8 | 2 | NEW | WOUNDED | 2 / 1 / 2 | Supporting lemma correct; the stated classification of 93-pieces with a degree-6 row is false (explicit 93-one piece with no degree-1 line). Corrected list obtained by enumeration. |
| Y4 | 2 | VARIANT (tri_pg.py with two pins) | SURVIVES untested | 1 / 1 / 1 | A guess; no evidence either way; it is a sub-case of wall 2 with no new handle, and the N = 80 stack shows two perfect same-colour slots coexist with N = 80. |

Nothing was killed outright. Four proposals carry a false or unsupported stated claim (Y1, Y8, Y11, Y12).

## What was run versus only read

Ran, with the critic's own code in `critic-work/`:

- `v80.py`, `v80all.py`: independent check of `stack80.txt` and of all 32 class-bit choices (Y2).
- `ls14.c`: own exact-cover enumeration for the two a = 14 cases of BF-94 (Y5, Y3).
- `pgc.py`: own PG(2,4); degree and unjoined-pair profiles of the 96-piece and the four 95-pieces; the 93 example
  (Y5, Y6, Y9, Y10).
- `t95.py`: independent re-derivation of the T95 side and slice type table and the certificate in exact rationals
  (Y9).
- `idn.py`: (I1)–(I4), the Y11 identity and inequality on 60 random 20 × 20 matrices; hill-climb on Y1's
  inequality (D).
- `z5.py`: block sizes of an order-5 collineation on the anti-flag piece (Y7).
- `k5.py`: counterexamples to κ ≤ 5 (Y11).
- `ls93.c`, `w93b.py`: enumeration of the degree-6 branch at 93 ones and an explicit counterexample (Y8).
- `y12q3.py`, `y12q4.py`: Y12's own q = 3 calibration, and q = 4 domain and compatibility rates.
- `planes.py`, `six.c`, `six2.c`, `ext.py`: six-affine-planes exact cover over the standard plane and its 10
  derived planes, then the 17th-row test (Y2 Conjecture A).
- `cdcl.c`, `genA.py`: a home-made CDCL solver and the Conjecture A instance. This did NOT work: it could not even
  re-find the known 16-row block in 300 s, so Y2's test (i) and Y13's test are not run in SAT form.

Only read (not executed, or executed only as a cross-check): the seats' `p94*.c`, `slicetypes.py`, `ident.py`,
`sa*.c`, `fibres.py`, `checks.py`. The seat's `affine80.build` was imported once, with the critic's own checker.

Not run at all: Y4's q = 3 two-pin enumeration, Y10's test (2), Y2's symmetric SAT (ii), any literature search.

## The headline items

### Y2: the N = 80 stack

- **Verified.** `stack80.txt` is three 20 × 20 blocks. 0 monochromatic boxes (direct 8-cell test and slot test),
  N = 80 (N₁ = 32), slot sizes E01 92, F01 96, E02 92, F02 96, E12 92, F12 92, S₃ = 560 = 400 + 2N. All 32
  class-bit choices give the same sizes and N.
- **Against the notes.** `upper/README.md` records N about 48 by annealing and 54 with one slot pinned at k = 20.
  So 80 is a large jump in the known lower bound. It does not refute the target N ≤ 84, but the gap is now 80
  against a threshold of 85, so "local search is nowhere near" no longer reassures.
- **Lemma (b) is correct.** With 16 rows full in all six slots, each slot is AG(2,4) on them (BF-9 Lemma 1). An
  outside row lies inside one parallel class per slot (Lemma 3's argument, which does not need the slot to be
  large). A 111 cell at column c0 puts all three colour-1 supports inside the class of c0 when classes are shared.
  That leaves at most 4 majority-1 cells, so at least 16 majority-0 cells for three supports of size at most 4.
  Same for 000.
- **The hypothesis in (b) is a real restriction.** There are many 16 × 20 × 3 stacks with all six slots equal to
  AG(2,4) in which the planes are different planes. Example: colour-1 planes all standard, F01 standard, F02 and
  F12 the plane derived with respect to three parallel classes (lines replaced by Baer subplanes). 43 plane
  choices out of 2 × 11⁴ (first plane standard or one derived, by symmetry) have solutions, each with more than
  10⁶ labellings.
- **Conjecture A survived.** On 344 such stacks (8 random labellings per plane choice, each re-verified as six
  planes) every possible 17th row was enumerated exactly: none has a constant cell. This is a sample of
  labellings, exhaustive only over the plane choices within "standard plus its 10 derived planes". Every column in
  every solution had t in {0, 4}; no column with t = 2 appeared.
- **A useful reduction.** A 17th row is legal iff, in each slot, its columns are pairwise parallel in that slot's
  plane. So Conjecture A reduces to classifying the 16 × 20 six-plane stacks. That classification is an
  exact-cover problem over line labellings and runs in seconds per plane choice. SAT is the wrong tool here.
- **Not done:** Question B (N ≥ 85) and Y2's SAT tests. The seat's "minutes" estimate for test (i) looks
  optimistic.

### Y5 and Y3: BF-9 at 94

- **Degree bound at 94.** d = 6 needs 69 ones in a 19 × 14 block, where the minimum sum of C(r,2) is 93 > 91;
  d = 7 gives 90 > 78. Correct.
- **a ≥ 16.** Four leftover columns carry at least 14, two in one class at most 5, so 13 < 14. Correct.
- **a = 15.** Degrees are (4,4,4,4,3); Lemma 5's first paragraph does not use the deficient columns, and the
  "class or pencil" argument goes through for a 3-set. Correct.
- **a = 14.** Sum k = 70 and sum of k² is 250 or 252 by parity, giving exactly the three profiles 4¹⁰3¹⁰,
  4¹¹3⁸2¹, 5¹4⁸3¹¹. The 5-row is impossible (20 further rows needed, 19 exist). Correct.
- **"Four pairwise disjoint lines" in AG(2,4) minus {a, b}.** Redone: such a set is a parallel class, or four of
  the five lines through a, or four through b; every mixed set fails. Correct.
- **Enumerations, re-implemented.** Profile 4¹⁰3¹⁰ with one uncovered pair: 0 structures (3.8 million nodes).
  Profile 4¹¹3⁸2¹: 1296 labelled solutions with the lines through one point fixed, all with a bipartite
  intersection graph on the 3-lines, which forces AG(2,4) minus two points. Both match the seat's numbers exactly.
- **93 example.** Built with the critic's own plane: 93 ones, C4-free, one row of degree 6. It cannot embed.
- **Do the two seats agree?** Yes, on every case, on the three profiles and on the final list (flag minus two
  incidences, or anti-flag minus one). Y3 left case (v) unenumerated; Y5 closed it. Both note that q = 3 is not a
  fair calibration (the degree bound fails at 43 ones); that table was confirmed, including "q = 5 holds to Z − 3".
- **Caveat.** This is still a hand proof plus two small enumerations, not a formal audit. No literature search.

### Y9: "no box-free 20-cube has all slots ≥ 95"

The critic believes it. What was checked:

- **Identities.** (I1) follows from C(r,2) + C(20−r,2) = 90 + (r−10)². (I2) from #11 − #00 = ρ_i + ρ_j. (I3) from
  tr((MᵀM)²) = tr((MMᵀ)²). (I4) is their combination. All hold on 60 random matrices. The bookkeeping identity
  "Σt² = 2Σt − n₁ + 4c + 8b" was checked pair type by pair type.
- **Piece facts.** With the critic's own plane: the 96-piece and the anti-flag have all deficiencies in {0, 1}.
  The three flag-minus-incidence types have one row with deficiency 2, or one such column, or neither. So at most
  one special per slot, none in a 96-slot.
- **Side types.** All integer 20-vectors with pair sums in [−2, 2] were enumerated without the seat's a-priori
  restrictions (entries up to 3 allowed): 38 with |δ| ≤ 1. The seat reports 33; `slicetypes.py` additionally
  drops sides with h > 100, which may account for the gap. The two counts were not reconciled; the 68 slice types
  agree.
- **Slice types.** The critic's version solves each side's counts as a small integer program instead of using the
  seat's closed formula. Result: 68 feasible slice types, same as the seat. The minimum of
  specials − 8·energy + 60 is 0 over even slices (attained at energy 8 with 4 specials, and at energy 12 with 36).
  Over odd slices it is −14 (energy 14, 38 specials). Same as the seat.
- **Supply and totals.** Each special is one line of one slot, and each slot has at most one. So total demand over
  the 60 slices is at most the number of 95-slots, which is 1440 − ΣE under the hypothesis. Slice energies sum to
  2ΣE. So 17ΣE ≤ 5040 + 14K, that is ΣE ≤ 296.47 + 0.82K.
- **Step 5.** |δ_i + δ_j| ≤ 1 forces all slice weights δ in {−1, 0, 1} with at most one +1 and one −1 per
  direction, so K ≤ 6. Each odd slice forces at least 18 slots of 96 in its direction, and
  E_b = 100 + (number of 96-slots). So ΣE ≥ 300 + 18K. Contradiction for K = 0..6 in exact rationals
  (K = 0: 300 > 5040/17).
- **Missing case?** Four places were examined and none found: negative deficiencies (excluded, degrees are at most
  5); pair types (2,1) and (2,2) (counted); parity of the leftover (a true necessary condition); which axis a
  special belongs to (irrelevant, one per slot in total).
- **How thin.** At ΣE = 300 the demand is at least 1200 specials against a supply of at most 1140. The margin is
  one special per slice.
- **Limits.** It says nothing about cubes with a slot at 94 or below, and nothing about triples. With 94-slots
  allowed the energy floor E_b ≥ 100 disappears and the fully balanced regime passes, as the seat says.

### Cheapest tests that were named but not run by the seats

- **Y7 (run, by hand): UNSAT.** See the proof under Y7 below.
- **Y12 (run).** See Y12 below.
- **Y1 (run, on paper plus Y9's table).** Unbalanced profiles fit. See Y1 below.
- **Y8 (run).** Produced a counterexample. See Y8 below.
- **Y11 (run).** Produced a counterexample. See Y11 below.
- **Y2 test (i), Y13 (attempted, failed).** The home-made solver is too weak; replaced for Y2 by the plane-level
  exact cover above.
- **Y10 test (2), Y4 (not run).**

## Remaining proposals

### Y7: Z₅-invariant Case II

- (i) is correct: cell orbits have size 5, so N = 85 and all six slots are 95.
- (ii) "each slot is an anti-flag" is correct: the three flag-minus-incidence types have an unjoined-pair graph on
  8 rows or a unique special line, neither compatible with a fixed-point-free order-5 action.
- (ii) "rows and columns split 15 + 5 for every slot in the same way" is not justified, and is in fact impossible
  (see below). It is not needed for the SAT encoding as described.
- **The claim itself is true by hand.**
  - Write a = 0..3 for row orbits, b for column orbits. In an invariant anti-flag slot, one row of orbit a has,
    inside column orbit b, exactly 1 one if a is the slot's deficient row orbit or b its deficient column orbit,
    and otherwise 0 or 2. Verified in `z5.py`: block sizes (1,1,1,1), (1,2,0,2), (1,0,2,2), (1,2,2,0).
  - In the stack, the five cells of a row inside block (a, b) lie in 5 + 2c slots in total (c = constant cells
    there), an odd number. So for every (a, b) the number of slots with "a deficient or b deficient" is odd.
  - Let n(a,b) count slots whose deficient pair is (a, b), with row and column sums r_a and c_b. Then
    r_a + c_b − n(a,b) is odd for all 16 pairs. Summing over b gives 3r_a + 6 even, so every r_a is even; likewise
    every c_b.
  - Hence every n(a,b) is odd, so there are at least 16 slots. There are 6. Contradiction.
- Value: a clean negative result on one symmetric family. It does not transfer to the asymmetric case, because the
  block sizes are only quantised under the symmetry.

### Y10 and Y6: two-axis duality

- The duality is a tautology and correct. Fibre shapes re-computed: 96-piece K4 / K4; anti-flag K5 / K5;
  flag-minus-incidence types with (10, 10), (9, 10), (10, 9) unjoined pairs and the degree sequences the seat
  lists. The bound 6 + 4d is plain convexity and correct.
- Y6's counting identity is correct and "not all anti-flags" (190 = 4|H|) follows. It is subsumed by Y9.
- Y10's heuristic "components need 22 vertices" covers only two component types. The 14 planes of AG(3,2) on 8
  points (each pair in 3 planes) plus one K5 with its five K4s give 19 cliques and 38 edges on 13 vertices. So the
  fixed-x condition is satisfiable; nothing local kills it.
- Conjecture C is too loosely specified to test. Y10 (iii) repeats (I1), the parity fact and (I3).

### Y13: toolkit and the q = 3 warning

- The full-row count (q+1)(6−q)/2, the 4.5 argument and the row inequalities check.
- "399 vs 400" could not be matched to any count in the notes.
- Its test needs `case2.py`. The stand-in was the 16-pinned-row instance with all six slots full, run on a
  home-made solver. It timed out at 300 s in base form, at 100 s with slice-weight clauses added, and at about
  105 s with slice-weight plus "at least one common column" clauses. Inconclusive, not evidence against.

### Y12: row-type search

- R1–R4 check, including "every unjoined pair of a 95-piece contains a deficient row".
- **Wrong number.** A full row with E12 pinned has C(5,t)·15!/((5−t)!³t!³) completions: 7.6e5, 4.7e8, 7.6e9,
  7.6e9, 4.7e8, 7.6e5 for t = 0..5, total 1.6e10. The text says 1e4 to 1e7.
- **q = 4 feasibility.** Sampled pair-compatibility is about 1.8% (t = 2 against t = 2), so about 1.4e8
  compatible second rows per first row. Under rough independence the tree only thins after six or seven full
  rows, and Case II guarantees only five. Explicit row enumeration is out; it would need a cell-level search with
  the row counts as constraints.
- **q = 3 calibration (its own test).** 31,920 configurations per full row (matches the seat). Compatible second
  rows per fixed first row: 120 to 3891, mean 1113. Third row: mean 36. Fourth: mean 1.5. So the filter is strong
  among full rows. The stated kill criterion ("≥ 10⁶") can never trigger at q = 3, where a row has only 31,920
  options.

### Y1: axis coupling

- (A)–(D) are correct. (B) and (C) are Y9's (I1) and (I2). (D) is the known inequality with constant (n−2)/2;
  hill-climbing on integers in [−10, 10] found nothing below 9. The stated consequences check, including "sum of
  E-deficiencies over 19 partners is 5" in the balanced case.
- **The conjecture is unsupported.** Profile b = (+1, −1, 0¹⁸) with ρ = (+1, −1, 0¹⁸) passes (B)–(D) with all
  ε ≤ 2 and no deficiency-2 line: 36 pairs at ε = 1, 31 at (1,1), the rest 0. Y9's table confirms this slice type
  needs 0 specials. So a few unbalanced lines per slice are free at the degree level, exactly the failure the seat
  predicted. Under the ≥ 95 hypothesis the conclusion even goes the other way (E_b ≥ 100).

### Y11: stability constant

- The identity X_cols + X_rows = Σt² − 200 + 10(s + s′) + δ² and the bound are correct (algebra, and 60 random
  matrices). The summed form with 21360 is correct.
- **κ ≤ 5 is false.** Witness in the range the seat named: PG(2,4) minus a line l and four points of l (20 lines
  by 17 points, 84 ones), plus three new columns each with a single one, all on the same degree-5 row. That gives
  87 ones, C4-free, X = 48 > 5 × 9 = 45. Trivial witness: the zero matrix, X = 800 > 480. By hand (not run), a
  60-one piece of a plane gives 188 against 180.
- What survives: the inequality, and possibly a statement with a larger constant. With the trivial ratio 8.33 it
  would still give ΣD ≥ 781, but no bound on κ is known.

### Y8: 93-pieces

- The equality lemma is correct (three block profiles, at most one uncovered pair).
- **The classification is false.** Take PG(2,4) minus a line l and points a, b on l (rows = lines, 19 columns =
  points). Pick a row x through a third point of l and a full point p on x. Split column p into two columns
  {x, y1, y2} and {x, y3, y4}. Result: 93 ones, C4-free, row x of degree 6, row degrees 4⁸5¹¹6¹, column degrees
  3²4³5¹⁵. There is no line of degree 1, so it is not "plane piece on 20 × 19 plus a pendant one". The matrix:

```
10000001000100010000
01000000100001000010
00010000001010000100
00100000010000101000
11110000000000000000
10001000100010001001
00000010001000100011
00000100010001000101
00000001111000000000
01001001000000100100
00010011000001001000
00100101000010000010
00000000000000011110
00101000001001010000
01000010010010010000
00010100100000110000
00000000000111100000
00011000010100000010
00100010100100000100
01000100001100001000
```

- **Corrected picture (critic's enumeration, unaudited).** For a degree-6 row, the 19 × 14 block is always the one
  structure from the seat's example (1296 labellings, profile 4¹¹3⁸). Profile 4¹²3⁶2¹ has none; profile 5¹4⁹3⁹
  has structures but none can be split into six classes. The six columns through x can have class sizes
  (4,4,4,4,3,0), (4,4,4,4,2,1), (4,4,4,3,3,1), (4,4,4,3,2,2), (4,4,3,3,3,2) or (4,3,3,3,3,3). So the degree-6
  branch is a small explicit family, larger than stated. The degree ≤ 5 branch at 93 is untouched.

### Y4: two perfect same-colour slots

- Not tested. The profile arithmetic it relies on (nine leftover profiles, eight with three perfect slots) is
  right.
- The N = 80 stack has F01 and F02 both perfect, so the configuration itself exists comfortably; the conjecture
  needs the other four slots to lose 8, and there they lose 16.
- It is wall 2 restricted to a sub-case, with no new tool. Its q = 3 test is heavy and q = 3 is a doubtful
  calibration.

## Ranking of survivors

1. **Y9** (T95). A real cube-level partial theorem with a short exact proof.
2. **Y5** (with Y3). A real extension of BF-9, sharp at 93.
3. **Y2**. The record stack, a correct lemma, and the question that decides whether walls 1 and 2 are true at all.
4. **Y7**. True and now proved by hand; small.
5. **Y10 / Y6**. Correct coupling, no bite yet.
6. **Y13**. Sensible warnings, no result.
7. **Y4**. Untested guess.

Wounded, in order of what survives: Y8 (a corrected list exists), Y12 (bookkeeping right, plan not feasible at
q = 4), Y11 (inequality right, constant wrong), Y1 (lemmas duplicated by Y9, conjecture unsupported).

## Single best next step

Decide Y2's Conjecture A and Question B at the plane level, not with SAT. The whole triple route rests on N ≤ 84
and an algebraic stack now reaches 80. The cube seat should know whether 85 is reachable before spending more on
walls 1 and 2.

Exact first task: take `critic-work/six.c` (six affine planes on 16 points, exact cover over line labellings,
seconds per plane choice) and make it exhaustive in two ways.

1. Enumerate all labellings for the 43 plane choices instead of sampling, and run the 17th-to-20th-row test
   (`critic-work/ext.py`) on each, recording the best N.
2. Replace the 11-plane list by every affine plane on the 16 points that shares at least 8 lines with the
   standard one, generated by repeated derivation.

If every stack found has N ≤ 80, write that up as "16 commonly full rows imply N ≤ 80 within this class" and move
to 15 commonly full rows using BF-9 Lemma 5. If any stack gives N ≥ 81, that is the new record and the route's
truth is in doubt.

In parallel, at low cost: a formal audit of Y9 and Y5 as the next two numbered results. `critic-work/t95.py` and
`critic-work/ls14.c` are independent second implementations.

## Overlaps

- **Y3 = Y5.** Same theorem, two seats; Y5 finishes the case Y3 leaves open.
- **Y1 (A)–(C) = Y9 (I1), (I2) and its preamble = Y10 (iii).** Three seats found the slice identities; only Y9
  turns them into a certificate (Y10 (iii) also states (I3)). Y11 is a corollary of Y9's identities (same seat).
- **Y6 = Y10 (i)–(ii).** The duality between non-collinear row pairs and non-concurrent column pairs, two seats.
- **Y12 (R1), (R2) = the s3 preamble's row accounting = Y13 (ii).** Y12 (R2) is also (I2). Y12 (R4) is the
  README's sunflower remark with a count.
- **Within s2:** Y8 and Y4 both depend on Y5; Y12 uses Y5 for its domain.
- **Within s3:** Y13 is the encoding for Y2 and Y7; Y7 and Y2 share the (F, ε) form.
- **Within s1:** Y3 feeds Y9's possible extension to 94; Y6 and Y11 are by-products of Y9.

Time spent (minutes): 32
