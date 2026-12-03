# Idea tournament on Erdős #757: a measured method experiment (2026-12-03)

Status: **method note and data**. The in-house audit (PR 4584) passed three things only: Lemma PATCH in the
corrected form below, the reruns of the LOC(1,1) and 11-point counterexamples, and that the tables match the
critic report. Everything else is unaudited. Nothing here is a proved result of the lab. Every mathematical
statement below is either a conjecture, a hand argument that has not been through the in-house audit, or a
computation run once by one seat and re-run once by a critic seat.

## The question

When a proof is stuck, do several AI idea seats in a deliberate setup find a better next step than one idea seat?
The worry is that seats given the same brief converge on the same idea, so the extra seats buy nothing.

## Design

- **One brief, three blind seats** ([`BRIEF.md`](BRIEF.md)). Same model, same files, same three open walls of the
  A′ proof (HT5″; shape (α)/ROT; case (A)), same output template, at most five proposals each. No seat could see
  another's work.
  - Seat A: finite geometry and structure lens.
  - Seat B: counting, weighting and LP lens.
  - Seat C: **control**, no lens. It stands in for a single idea seat working alone.
- **One blind critic.** The nine proposals were shuffled and relabelled X1..X9
  ([`packet-anonymised.md`](packet-anonymised.md)). A fourth seat was told to break them: check novelty against
  `NEGATIVE.md` and the notes, check each hand argument, re-run the most load-bearing computation with its own code,
  and try to refute each conjecture. It did not know which seat wrote which proposal, or that one seat was a
  control. Report: [`critic-report.md`](critic-report.md).
- **"Tournament" = seats A + B + critic. "Baseline" = seat C alone.** The critic also scored seat C's proposals,
  so the arms can be compared on one scale.
- Measures fixed before the run: proposals that are new versus already tried, proposals that survive the critic,
  proposals the proof seat can act on within about a day (critic's actionability score ≥ 2), and rough cost.

Key to the anonymised IDs: seat A wrote X3, X4, X5, X9; seat B wrote X1, X7, X8 and the finding F1; seat C wrote
X2, X6. Files: [`proposals-A-geometry.md`](proposals-A-geometry.md),
[`proposals-B-counting.md`](proposals-B-counting.md), [`proposals-C-control.md`](proposals-C-control.md).

## Results

| | Seat A (geometry) | Seat B (counting) | Seat C (control) |
|---|---|---|---|
| Proposals | 4 | 3, plus 1 finding | 2 |
| Rated new by the critic | 3 | 0 (the finding is new) | 2 |
| Variant of something in the notes | 1 | 3 | 0 |
| Re-find of a recorded dead end | 0 | 0 | 0 |
| Survive the critic | 2 (X4, X9) | 0 (finding F1 confirmed) | 2 (X2, X6) |
| Wounded (a stated claim refuted, a remainder stands) | 0 | 3 (X1, X7, X8) | 0 |
| Killed (main conjecture refuted) | 2 (X3, X5) | 0 | 0 |
| Actionable within a day | 2 (X4, X9) | 1 (F1) | 0 |
| Walls addressed | 1, 3, global | 3, global | global |
| Ideas the seat itself tested and dropped | 6 | 4 | 5 |
| Cost: model tokens / minutes / tool calls | 314k / 52 / 47 | 235k / 19 / 28 | 338k / 38 / 51 |

Critic: 237k tokens, 50 minutes, 35 tool calls.

| | Tournament (A + B + critic) | Baseline (C alone) |
|---|---|---|
| Proposals and findings | 8 | 2 |
| Survive an adversarial check | 3 (X4, X9, F1) | not checked in this arm |
| Actionable within a day | 3 | 0 |
| Conjectures refuted before reaching the proof seat | 4 | 0 |
| Model tokens | 786k | 338k |

### What the comparison shows

1. **The seats did not converge.** The critic found no two seats proposing the same idea. But the control also
   differed from both lens seats, so with one run we cannot say the lenses caused the spread; three independent
   seats may spread anyway. What the lenses visibly changed is *where* the seats worked: only the geometry seat
   attacked wall 1, the wall the proof seat is actually on, and nobody attacked wall 2.
2. **The tournament produced three things the proof seat can use; the single seat produced none.** The control's
   two proposals (a fractional form of A′ and a transfer conjecture) were both rated new and sound, but they are a
   long programme with no first step. At about 2.3 times the cost, the tournament gave a next step for HT5″ (X9), a
   uniform statement covering case (A) and Conjecture B (X4), and a correction to the lab's own case-(A) notes (F1).
3. **Most of the measurable gain came from the critic, not from the second generator.** In about 50 minutes it
   refuted four stated conjectures with explicit witnesses (CONF, SLICE-1, TERN-TIGHT, T\*-PM). Two of those had
   been reported by their authors as tested and surviving:
   - SLICE-1 ("every bad set is fixed by one swap") passed the seat's exhaustive check on 120 extremal circuits
     and its samples up to 56 points. An adversarial search found thousands of 20-point counterexamples. The
     seat's conclusion that "F₇-freeness is visibly used" rested on non-adversarial samples.
   - For CONF the seat named a census as the cheapest test and ran weaker tests instead. The census refutes it at
     11 points.
   Without the critic these would have gone to the proof seat as "tested, no failure".
4. **Seats were over-confident on the proposals that died.** Self-rated chance of surviving the cheapest test:
   CONF 65% (killed), SLICE-1 45% (killed), TERN-TIGHT 35% (killed), T\*-PM 60% (killed); against PATCH-HT5 85%
   and A′_ext 55% (both survive so far).
5. **No seat re-proposed a recorded dead end.** All three were told to read `NEGATIVE.md` first. The lab's single
   idea seat, working over several days before this rule was written down, re-found one recorded dead end and had
   two further proposals refuted by the proof threads after hand-off (its log is in the lab's notes). In the
   tournament the refutations happened before hand-off, at the critic.

### Limits

- **One run.** Every number above is a single sample. Nothing here is a rate.
- The lens and the seat are confounded (one seat per lens), and seats chose how long to work (19 to 52 minutes).
- One critic, one rater, time-capped at about 20 minutes per item. "Survives" means "not broken in that time".
  The critic's own code and witnesses have not been audited; two witnesses (the 11-point configuration against
  CONF and the 9-point circuit) were re-checked by brute force when this note was written.
- "Actionable" is the critic's judgement, not an outcome. The real test is whether X9 moves HT5″.
- The control is a fresh seat with the brief, not the lab's long-running idea seat with its accumulated context.

## Mathematical by-products (all unaudited)

Survivors, in the critic's order:

1. **X9, PATCH (wall 1).** Lemma PATCH: a "cheap patch" (Y, I) of an HT5 web M, disjoint from the five points, can
   be deleted and the HT5 obstruction passes to M − Y. Conjecture PATCH-HT5: every HT5 web on ≥ 13 points has such
   a patch. Together they would replace the sparsity statement HT5″ by a statement about M alone, where deletion
   and induction are allowed. Evidence: 32 of 32 configurations at 19 points, 372 of 1,088 at 21 points, no
   failure. All evidence is one family (12-point kernel plus a (7,6,3) or (9,9,4) patch).
   Corrected form of the lemma's consequence (critic and Auditor): with W = Z + gadget, s(W) = s(Z) − 1 ≤ 0, so
   every component of W has slack 0 and **the component of W carrying the gadget is a 14-point block** (not W
   itself, since Z may be disconnected); any other component of Z is a slack-0 piece on its own. The proposal file
   keeps the seat's original wording.
   Gap noted by the HT5″ owner after hand-checking the lemma: PATCH ends with "H − Y is a block plus other
   blocks", not yet with a contradiction. One still needs that an atom on ≥ 29 points cannot be blocks plus a
   self-covering patch Y with τ(H) = Στ(blocks) + |I|.
2. **X4, A′ with rank.** 9τ ≤ 3n + 2m − r(H) for every linear F₇/Q8-free 3-graph, with no sparsity assumption
   (a dependent edge weighs 2). On Q it is A′; at one dependent edge it is Conjecture B's sparsity case and
   "case (A) is empty". New equality cases: a 9-point circuit and four cubic 13-point configurations.
3. **F1.** LOC(1,1) is false from 38 points: five explicit F₇/Q8-free circuits (38 and 56 points) with a maximal
   hub set of val k − 1 that no (1,1) move improves. LOC(2,2) is not refuted. `CASEA.md` §3.3 and §3.6 need a
   correction once this is audited.
4. **X2 / X6, WA′ and TRANSFER.** A fractional form of A′ (transversal distribution with marginals
   ≤ 1/3 + d(v)/27), modelled on Dvořák–Sereni–Volec's fractional Heckman–Thomas theorem. Zero failures on all
   data, exact on the nine blocks; no proof route for leaves or 2-edge cuts.
5. Remainders: SLICE-0 and Lemma CROWD (X7), NW (X1), the F₃-cokernel invariant of the blocks (X5), CONF₂
   (9τ ≤ 4v + 2 for cubic configurations, a case of X4).

Negative results with witnesses (for `NEGATIVE.md` once audited):

| Statement | Refuted by |
|---|---|
| CONF: 9τ ≤ 4v for connected cubic linear F₇/Q8-free configurations | five 11₃ configurations with τ = 5, four 13₃ with τ = 6 (critic) |
| SLICE-1: every bad (k+1)-slice set has an improving single swap | 20-point F₇/Q8-free circuits with stuck sets (critic) |
| TERN-TIGHT: leafless slack ≤ 1 webs attain the ternary colour-class bound | 14 leafless classes at (12,10,5) (critic) |
| T\*-PM: a waste-free witness exists for every non-block with Δ ≤ 3 | the 9-point tree 012, 034, 156, 278 (critic) |
| LOC(1,1) at 38 points and beyond | seat B's saturated circuits, confirmed by the critic |
| A′ with unchanged weights one level above sparsity | 9-point near-cubic circuit, slack −1 (seat A) |
| 9τ₃ ≤ 3n + m for the ternary bound τ₃ | 20 of 219 classes at (12,10,5) (seat A) |
| RB: a 3-colouring with Σ(3 − #colours) ≤ m/3 | 3 of 316 near-tight classes (seat C) |
| WA″: any split of an edge's 1/9 among its points | 9 of 316 near-tight classes (seat C) |
| FS: any one point's marginal can drop by 1/9 in a non-block | 4 of 297 near-tight classes (seat C) |

Witnesses are in the proposal files and the critic report. Scripts: `critic-work/` (critic),
`seat-scripts/` (seats; A = `a/`, B = `b/`, C = `c/`). The repo's own scripts could not run in the seats'
containers (no `networkx` / `pysat`), so every seat and the critic wrote small independent checkers.

## Recommended next step for #757

Hand X9 to the HT5″ work: (1) audit Lemma PATCH with the disconnected-Z case fixed; (2) run
`critic-work/patch21.py` over all 25,589 classes of the (21,19,9) cell, about 1.5 core-hours, where one
configuration with no patch refutes PATCH-HT5; (3) build HT5 webs at 23 to 28 points outside the one family seen
so far and run the same test.

## Follow-up (2026-12-03, later the same day)

- PATCH-HT5 was run on the whole (21,19,9) cell by the seat that owns HT5″: all 1,088 HT5 configurations have a
  cheap patch, always of type (9, 9, 4). (That full run is PR 4587 and was still under audit when this was written.) After a proof attempt the same seat judged PATCH-HT5 to be closer to a
  restatement than a reduction: in a least counterexample Lemma 0 already gives 9|I| ≥ 3|Y| + e(Y) for every
  self-covering (Y, I), so PATCH-HT5 amounts to "HT5″ plus the rest covers itself". The tight-set calculus from the
  same proposal is being kept. So this run's top-ranked "actionable" item passed its test but has not yet moved the
  wall; "actionable" as scored by the critic is not the same as progress.
- A second run of the same experiment, on the box-free cube, is in
  [`../../../box-free/tournament/README.md`](../../../box-free/tournament/README.md), with a comparison of both runs.
