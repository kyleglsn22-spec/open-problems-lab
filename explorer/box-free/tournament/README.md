# Idea tournament on "no box-free 20-cube": second run of the method experiment (2026-12-03)

Status: **unaudited method note and data.** The mathematical statements below are candidates. Each was produced
by one seat and re-checked once by a critic seat with its own code; none has been through the in-house audit.

This is the second run of the experiment described in
[`../../erdos757/aprime/tournament/README.md`](../../erdos757/aprime/tournament/README.md), with the same design
on a different problem, so the two runs can be compared.

## Design (same as run 1)

- One brief ([`BRIEF.md`](BRIEF.md)), three blind seats, same model, at most five proposals each: seat A with a
  finite-geometry lens, seat B with a counting / LP lens, seat C with no lens (**control**, standing in for a
  single idea seat).
- The 13 proposals were shuffled and relabelled Y1..Y13 ([`packet-anonymised.md`](packet-anonymised.md)); a
  fourth seat, blind to authorship, tried to break them ([`critic-report.md`](critic-report.md)).
- "Tournament" = seats A + B + critic. "Baseline" = seat C alone.
- One change from run 1: the brief passed on run 1's lessons (run your own cheapest test, test adversarially,
  do not trust the q = 3 analogue blindly).

Target: the cap-19 route of [`../upper/README.md`](../upper/README.md) after BF-9
([`../stability/README.md`](../stability/README.md)). Wall 1 = Case II (all six slots of a triple at 95), wall 2 =
Case I (a slot at 96), wall 3 = any other route.

Key: seat A wrote Y2, Y7, Y10, Y13; seat B wrote Y3, Y6, Y9, Y11; seat C wrote Y1, Y4, Y5, Y8, Y12.

## Results

| | Seat A (geometry) | Seat B (counting) | Seat C (control) |
|---|---|---|---|
| Proposals | 4 | 4 | 5 |
| Rated new by the critic | 3 | 3 | 1 |
| Variant of something in the notes | 1 | 1 | 3 |
| Duplicate of another seat's lemmas | 0 | 0 | 1 |
| Re-proposal of a recorded dead end | 0 | 0 | 0 |
| Survive the critic | 4 | 3 | 2 |
| Wounded (a stated claim refuted) | 0 | 1 (Y11) | 3 (Y1, Y8, Y12) |
| Killed outright | 0 | 0 | 0 |
| Actionable within a day (score ≥ 2) | 1 (Y2) | 1 (Y9) | 2 (Y5; Y8 in corrected form) |
| Seat's best item | Y2: explicit stack with N = 80 | Y9: no 20-cube with all slots ≥ 95 | Y5: BF-9 extends to 94 ones |
| Cost: model tokens / minutes / tool calls | 193k / 25 / 12 | 242k / 30 / 14 | 198k / 27 / 21 |

Critic: 270k tokens, 32 minutes, 35 tool calls.

Cost rows give the tokens, wall-clock minutes and tool calls recorded by the harness for each seat, in both runs.
The seats' own "time spent" estimates at the end of their files are larger and are not used.

| | Tournament (A + B + critic) | Baseline (C alone) |
|---|---|---|
| Proposals | 8 | 5 |
| Candidate results that survived an independent re-derivation | 2 (Y2, Y9), plus B's partial copy of Y5 | 1 (Y5) |
| False stated claims caught by the critic | 1 (plus one unjustified sub-claim) | 3 |
| Model tokens | 705k | 198k |

### What this run shows

1. **Each seat's best item was a different result, and the control's was as good as the lens seats'.** The
   control alone would have delivered the extension of BF-9 to 94 ones. So run 1's "single seat: nothing
   actionable" did not repeat. What did repeat: adding independent seats added *different* top results (the
   N = 80 stack and the all-slots-≥-95 theorem came only from the lens seats).
2. **There was real convergence this time.** Two seats proposed the same theorem (BF-9 at 94; one finished it, one
   left a case open), all three found the same slice identities, and two found the same two-axis duality. On a
   sharply posed question, blind seats overlap more than on run 1's broad one. The overlap was not wasted: two
   independent derivations of BF-94 that agree case by case are evidence for it.
3. **The critic again caught every false claim that was caught: four in this run**, three of them in the
   control's proposals (a wrong classification of 93-pieces, a domain size off by three orders of magnitude, an
   unsupported headline conjecture) and one in seat B's (a constant refuted by an 87-one matrix). It also ran the
   "cheapest tests" the seats had named and not run, and settled one proposal outright by a five-line hand proof.
4. **Fewer conjectures died than in run 1** (0 killed against 2 killed and 3 wounded of 9). The seats had been
   told run 1's lessons and did more of their own testing, but the problem also differs, so this is not
   attributable.

### Both runs together

| | Run 1: Erdős #757 (broad, long stuck) | Run 2: cube cap 19 (sharp, fresh) |
|---|---|---|
| Proposals (A / B / control) | 4 / 3 + 1 finding / 2 | 4 / 4 / 5 |
| Different seats, same idea | none | 3 overlaps, one a full theorem |
| Control's best item | sound but no first step | a candidate theorem |
| Best items unique to the lens seats | 3 | 2 |
| False stated claims caught by the critic | 4 conjectures (2 reported as "tested, no failure") | 4 claims |
| Tokens: tournament / baseline | 786k / 338k | 705k / 198k |

What two runs support, as case data and not as rates:

- A **blind critic with its own code** earned its cost both times. Eight false claims were stopped before reaching
  a proof seat, at roughly 250k tokens and under an hour per run.
- **Independent seats add coverage.** In both runs the best items of different seats were different results.
- **The lens itself is not shown to matter.** In run 2 the no-lens seat did as well as either lens seat, and the
  design cannot separate "different lens" from "another independent seat".
- **"Actionable" is not "progress".** Run 1's top-ranked item (PATCH) then passed its full test (all 1,088
  configurations at 21 points), but the seat that owns that proof judged it closer to a restatement than a
  reduction. The honest outcome measure is what the proof seats do with the items over the following days.

Limits are the same as run 1: one run per problem, one critic and one rater per run, a time cap per item, seats
that choose their own effort, and a control that is a fresh seat and not the lab's long-running idea seat.

## Mathematical by-products of run 2 (all unaudited)

Update 2026-12-04: items 1 and 2 are written up as BF-10 (`../cube95/README.md`) and BF-11
(`../stability/BF94.md`), each with a third independent check, and passed the internal audit (PR #4593).

1. **Y9 (seat B): no box-free 20-cube has all slots ≥ 95.** From exact per-slice identities linking the three axes
   (second moments of slice Gram matrices) and the BF-9 list of 95- and 96-pieces, a type table of 68 slice types
   and a dual certificate give a contradiction, with a thin margin (demand ≥ 1200 "special" lines against a supply
   of ≤ 1140). The critic re-derived the table and the certificate independently in exact arithmetic and believes
   it. It is a statement about whole cubes, not about a single triple, and says nothing once a slot has ≤ 94 ones.
2. **Y5 (seat C; Y3 from seat B agrees): BF-9 extends one step.** Every C4-free 20 × 20 matrix with ≥ 94 ones
   embeds in PG(2,4) (94 = flag minus two incidences, or anti-flag minus one). Hand cases plus two small
   exact-cover enumerations (0 and 1296 solutions), re-implemented by the critic. Sharp: an explicit 93-one
   C4-free matrix with a row of degree 6 does not embed.
3. **Y2 (seat A): an explicit box-free 20 × 20 × 3 stack with N = 80 constant cells (S₃ = 560).** File
   `seat-scripts/a/stack80.txt`, built by `affine80.py`; six slot sizes 92, 96, 92, 96, 92, 92; verified three
   times independently (seat, critic, and a brute-force check when this note was written). The previous best in
   the lab's notes was N ≈ 48 to 54; cap 19 by the triple route needs N ≤ 84. The slice weights are 196, 200, 200,
   so one slice is not balanced. The triple bound does not assume balanced slices, so the stack does count
   against the N ≤ 84 target, but the Case II SAT set-up in `../stability/case2.py` fixes 200 ones per slice and
   would not see it. Lemma: if 16 rows are full in all
   six slots and the six affine planes share their parallel classes, then N ≤ 80. Conjecture A: the same without
   the shared-classes hypothesis (no failure on 344 sampled stacks with different planes).
4. **Y7 (seat A, closed by the critic):** no Case II stack is invariant under a fixed-point-free order-5
   symmetry; five-line parity proof in the critic report.
5. Smaller true statements: the two-axis duality (Y10, Y6); the row-accounting toolkit and the warning that q = 3
   is not a faithful analogue of q = 4 (Y13); a slot-stability inequality ΣΨ ≥ 21360 (Y11).

Refuted claims, with witnesses in the critic report: the constant κ ≤ 5 in Y11; the classification of 93-pieces
with a degree-6 row in Y8 (a corrected six-case list is given); the "cube must be fully balanced" conjecture in
Y1 as a consequence of its lemmas; the search-size estimate in Y12.

## Recommended next steps for the cube

1. **Find out whether N = 85 is reachable before working further on walls 1 and 2.** The triple route needs
   N ≤ 84 for every stack and an algebraic stack now reaches 80. The critic's plane-level exact cover
   (`critic-work/six.c`, `ext.py`) runs in seconds per plane choice: make it exhaustive over labellings and over
   affine planes near the standard one, and record the best N.
2. **Audit Y9 and Y5** as candidate numbered results. Independent second implementations:
   `critic-work/t95.py` and `critic-work/ls14.c`.

Scripts: `critic-work/` (critic), `seat-scripts/a|b|c/` (seats). `pysat` was not available to the seats or the
critic, so nothing here uses the repo's SAT scripts.
