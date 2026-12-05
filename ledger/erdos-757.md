---
problem: Erdős Problem 757 (Tao constant C5b)
source: https://www.erdosproblems.com/757
lean_statement: FormalConjectures/ErdosProblems/757.lean (formal-conjectures 9097e2f)
status: Ma–Tang upper bound (4/7) Lean-checked and audited (internal); 4/7 now beaten: c ≤ 5/9 Lean-checked for all K (`Lab/Erdos757/FiveNinths.lean`, theorem `sSup_le_five_ninths`; internal audit 2026-11-25); best known lower bound (9/17) Lean-checked conditional on the Henning–Yeo theorem (claim 757-3), and now unconditionally: the Henning–Yeo Theorem 6 bound formalized (claim 757-4, internal audit 2026-11-26, pass with notes)
---

# Erdős #757: Sidon subsets of (4,5)-sets

## Statement
A finite set of reals is a (4,5)-set if every four of its elements determine at least five
distinct positive differences. What is the largest c such that every (4,5)-set A contains a
Sidon subset of size at least c|A|?

Auditor (2026-11-25): matches erdosproblems.com and the upstream Lean statement. `11 ≤ (B - B).ncard`
is exactly "at least 5 distinct positive differences", and by Ma–Tang Prop. 3.7 the inf over all
finite sets equals the asymptotic constant. Details in `ledger/audits.md`.

## Known results
| Bound or result | Reference | Checked by us? |
| --- | --- | --- |
| c > 1/2 | Gyárfás–Lehel 1995 | No |
| c < 3/5 | Gyárfás–Lehel 1995 | Yes: Lean proof of `≤ 7/12` (claim 757-1, audited internally) |
| c ≥ 9/17 ≈ 0.5294 | Ma–Tang, arXiv:2602.23282 | Yes (claim 757-4): every step in Lean, including the Henning–Yeo theorem |
| c ≤ 4/7 ≈ 0.5714 | Ma–Tang, arXiv:2602.23282 | Yes: Lean proof (claim 757-2, audited internally) |
| c ≤ 5/9 (reader's self-similar family); first set below 4/7: 65 points, 37/65 ≈ 0.5692 | Reader submission 7bkzb8, erdosproblemaday.com, Oct 2026 (unreviewed by humans) | Partly: S_K for K ≤ 8 checked by two independent solvers (CP-SAT, `explorer/erdos757/check_five_ninths.py`; HiGHS MILP, Auditor), so c ≤ 47/83 ≈ 0.5663 verified. **All K: c ≤ 5/9 checked by us**: exact computer proof `explorer/erdos757/gadgets/five_ninths_all_k.py`, and **Lean-checked** in `Lab/Erdos757/FiveNinths.lean` (`sSup_le_five_ninths`, standard axioms only) |
| No (4,5)-set beats 4/7 below 25 points; (16, 9) impossible | Salavatov, Zenodo 10.5281/zenodo.23494596, Oct 2026 | No |
| Exact f(n) for n = 6..15, 17, 19, 21 | Suresh Kannan 2026 (data and checker, Claude-assisted) | No |

## Claims
| ID | Claim | Author (person + AI/model) | Status | Evidence |
| --- | --- | --- | --- | --- |
| 757-1 | `erdos_757.variants.upperBound` follows from one 12-element (4,5)-set with largest Sidon subset 7 (7/12 < 3/5) | Claude (Opus 5.5), from the published f(12) = 7 | **checked** (internal audit 2026-11-25, pass with notes; outside review welcome) | `Lab/Erdos757/UpperBound.lean` (PR #4): witness {0, 92, 95, 107, 119, 184, 188, 190, 238, 261, 284, 384}, finite facts by `decide +kernel` (the Sidon bound goes through the 10 three-term progressions in the set), axioms only propext/Classical.choice/Quot.sound, leanchecker passes. Also `explorer/erdos757/check_n12.py`. Statement fidelity and witness confirmed by the in-house Auditor: `ledger/audits.md`, `audit/erdos757_check.py` |
| 757-2 | `sSup {c | IsAdmissible c} ≤ 4/7` (best known upper bound) follows from Ma–Tang's 14-element (4,5)-set with largest Sidon subset 8 | Claude (Opus 5.5), from Ma–Tang arXiv:2602.23282 §5.1 | **checked** (internal audit 2026-11-25, pass; outside review welcome) | `Lab/Erdos757/FourSevenths.lean`: witness {0, 136, 200, 243, 246, 249, 272, 286, 298, 323, 400, 528, 596, 1056}, same method as 757-1 (Sidon bound via the 12 three-term progressions), finite checks split into pieces so the kernel re-check stays at ~8.2 GB like 757-1. Axioms only propext/Classical.choice/Quot.sound. Also `explorer/erdos757/check_n14.py` |
| 757-3 | `HenningYeoBound → 9/17 ≤ sSup {c | IsAdmissible c}` (hence the upstream `1/2 < sSup`): Ma–Tang's lower bound, with the Henning–Yeo transversal theorem (Graphs Combin. 37 (2021), Thm. 7) as the only assumption | Claude (Opus 5.5), from Ma–Tang arXiv:2602.23282 §5.2 | **checked, conditional on Henning–Yeo** (internal audit 2026-11-25, pass with notes; outside review welcome) | `Lab/Erdos757/LowerBound.lean`: proves unconditionally that every (4,5)-set is weak Sidon, Sidon = 3-AP-free inside it, its 3-AP hypergraph has ≤ n edges, is linear, and has no copy of F7 (Gyárfás–Lehel Prop. 2.6, re-proved here by a 243-case check). Henning–Yeo enters as the hypothesis `HenningYeoBound`. Axioms only propext/Classical.choice/Quot.sound; leanchecker 7.0 GB |
| 757-4 | `9/17 ≤ sSup {c | IsAdmissible c}` and the upstream `1/2 < sSup`, **with no hypothesis**: the Henning–Yeo Theorem 6 bound (first half: `17τ ≤ 4n + 4m + h` for linear 3-uniform F7-free hypergraphs) proved in Lean; the strict part only in a corrected, weaker form used by the induction, hence their Theorem 7 and `HenningYeoBound` | Claude (Opus 5.5), from Henning–Yeo, Graphs Combin. 37 (2021) 867–890 | **checked** (internal audit 2026-11-26, pass with notes; outside review welcome) | `Lab/HenningYeo/` (Claims 1–15, `Theorem6.lean`: `theorem6`), `Lab/Erdos757/Unconditional.lean`: `henningYeoBound`, `nine_seventeenths_le_sSup_unconditional`, `erdos_757_lowerBound` (exact upstream type). Two issues in the paper are handled (see `ledger/henning-yeo-plan.md`). Axioms only propext/Classical.choice/Quot.sound; template checks split so each kernel re-check stays under ~7.4 GB |
| 757-5 | `17τ ≤ 8n − 8` for every (4,5)-set with `n ≥ 4` points (from Henning–Yeo Theorem 6 used directly), hence `f(20) = 12` and `f(22) = 13`, where `f(n)` is the least largest-Sidon-subset size over `n`-point (4,5)-sets of reals. These two values are **not new**: they were found earlier outside (hturcotte1/Erdos-757 certificates L010–L011, 2026-10-17; Salavatov, Zenodo 10.5281/zenodo.23494596). Ours is a different, short proof and the first Lean proof we know of | Claude (Opus 5.5), from the idea-seat argument in `explorer/erdos757/IDEAS.md` (item 1) | **Lean-checked** (standard axioms); internal audit pass | `Lab/Erdos757/EightN.lean`: `exists_transversal_eightN`, `exists_sidon_eightN` (a nonempty family of progressions has `m ≤ n − 2` via middles; isolated progressions split off; `theorem6` on the rest). `Lab/Erdos757/ExactValues.lean`: `IsF n k` (`f(n) = k`), `f_twenty`, `f_twentytwo`; upper bounds from separated unions (`union45`, via Cauchy–Davenport; `sidonLe_union`) of `UpperBound.A₀` (12 points, Sidon 7), its 10-point subset `D₀` = {0, 92, 95, 107, 119, 184, 190, 238, 261, 384} (Sidon 6) and `D₁ = 3000 + 6·D₀`. Witnesses: `U ∪ D₁` (22 points), `D₀ ∪ D₁` (20 points). Axioms only propext/Classical.choice/Quot.sound; leanchecker 7.0 GB and 7.5 GB |
| 757-6 | `9001/17000 ≤ sSup {c | IsAdmissible c}` (≈ 0.52947, above `9/17` ≈ 0.52941) and the upstream `1/2 < sSup`, with no hypothesis. Route: the Henning–Yeo Theorem 6 argument redone with weights `17000 τ ≤ 4009 n + 3990 m + 983 h` (strict slack 1021) for linear 3-uniform F7-free hypergraphs with no nonempty 3-regular sub-hypergraph (class K), plus sparsity of progression hypergraphs (every `S`, `|S| ≥ 2`, spans at most `|S| − 2` progressions), which gives class K and `3990 m + 983 h ≤ 3990 n`. New cases versus Henning–Yeo: pendant `H₁₀` gadgets (P0–P2) and the Claim 4.6 sub-case, closed by computer-checked local deletions | Claude (Opus 5.5), burst seats: reweighting and P0/P1 on paper (`explorer/erdos757/proof/perturbed-hy/`), P2 local check and Lean (seat 6) | **Lean-checked** (standard axioms); internal audit **pass** (PR 300, `ledger/audits.md`), including the novelty check: no proved lower bound above 9/17 found (Ma–Tang arXiv:2602.23282 is the latest) | `Lab/HenningYeoK/` (namespace `HYK`; reuses every weight-independent definition and all gadget `decide` files of `Lab/HenningYeo/`): `Theorem6.lean`: `theorem6K`. Local deletion checks as Nat bitmasks (`BitCheck.lean`: `checkB_sound`; `HrBit.lean`: `checkA_sound`), witness tables `P2D*.lean`, `HrB3/4.lean` (generators in `explorer/erdos757/proof/perturbed-hy/lean-seat/p2-gen/`, `hr-bit/`). `Lab/Erdos757/LowerBoundK.lean`: `apEdges_no3reg`, `isAdmissible_9001`, `nine001_le_sSup`, `erdos_757_lowerBound` (exact upstream type) |
| 757-74 | `17/32 ≤ sSup {c | IsAdmissible c}` (= 0.53125, above `9001/17000` ≈ 0.52947 of 757-6), with no hypothesis. Route: the proof of 757-6 with the weights changed to `32 τ ≤ 8 n + 7 m + h` (strict slack 3) on class K; the argument is unchanged, every `omega` step passes at the new constants, and the two witness-table families (Claim 4.6 `Hr`, pendant lemma P2) are regenerated. Final step: `7 m + h ≤ 7 n` by sparsity, so `32 τ ≤ 15 n` | Weights suggested by an external AI review of the repository (Gemini); check, `reweight.py` and Lean run by Claude (idea seat) | **Lean-checked** (standard axioms); internal audit **pass** (PR 4597), including the novelty check against Tao's table 5b | `Lab/HenningYeoW/` (namespace `HYW`, generated from `Lab/HenningYeoK/` by `explorer/erdos757/proof/perturbed-hy/reweight/reweight.py 32 8 7 HenningYeoW HYW LowerBoundW`): `Theorem6.lean`: `theorem6K`. `Lab/Erdos757/LowerBoundW.lean`: `isAdmissible_lb`, `lb_le_sSup`, `erdos_757_lowerBound`. `Lab/Spec.lean`: `erdos757_lower`. Notes: `explorer/erdos757/proof/perturbed-hy/reweight/README.md` |

## Log
- 2026-11-25: Picked for the first round. DeepMind's AlphaProof Nexus did not attempt it. Both
  known bounds are `sorry` upstream, so Lean proofs of them are a contribution to formal-conjectures.

- 2026-11-25: Claim 757-1 proved in Lean (PR #4). Builds against formal-conjectures 9097e2f
  with no sorry and standard axioms only. Our theorem proves the stronger `sSup ≤ 7/12`.
  Next: the lower bound `> 1/2` from Gyárfás–Lehel, or upstream the proof to formal-conjectures.

- 2026-11-25: In-house Auditor passed claim 757-1 (statement fidelity, axioms, independent witness
  check). Suggested next: Lean proof of `≤ 4/7` from Ma–Tang's 14-point set (best known bound).
- 2026-11-25: Claim 757-2: Lean proof of the best known upper bound `≤ 4/7` (Ma–Tang's
  14-point set). With this, the best known upper bound is formalized; the gap that
  remains open in mathematics is 9/17 ≤ c ≤ 4/7. Next: Lean proof of a lower bound.
- 2026-11-25: Claim 757-3: Ma–Tang's lower bound `9/17` in Lean, conditional on Henning–Yeo.
  All of Ma–Tang's own steps and the Gyárfás–Lehel F7 lemma are now formal. What remains for
  an unconditional `9/17` is formalizing Henning–Yeo (24 pages of hypergraph case analysis);
  an unconditional `> 1/2` would also need a hypergraph transversal theorem (Gyárfás–Lehel).
  Note (coordinator, 2026-11-25): an unreviewed claim puts the upper bound at 5/9.

- 2026-11-25: Novelty check (`ledger/novelty-check.md`). No complete Lean proof of either #757
  bound exists elsewhere (formal-conjectures still `sorry`; two loophole PRs closed unmerged), so
  757-1/757-2 are very likely the first. But 4/7 is no longer best: a reader's self-similar family
  claims 5/9 (all-depth argument AI-refereed, not checked by us); we verified S_K for K ≤ 8, so c ≤ 47/83.
  Next: a Lean proof below 4/7 needs a structured argument (relations stay inside each copy, plus the
  per-copy transfer bound); the 757-1/757-2 enumeration method cannot scale to 65 points.

- 2026-11-25: Search for a construction below 5/9 (thread "Improve Erdős #757 upper bound").
  Class: self-similar chains like the reader's family (copies glued on 2 points, copy min/max
  attached at an interior pair). The Sidon growth per copy is a 4×4 max-plus cycle mean, with a
  finite potential certificate. For the 5/9 family it gives h(S_K) ≤ 7 + 5K for every K
  (`explorer/erdos757/gadgets/transfer_certificate.py`; needs no geometry). The other half of an
  all-K proof (|S_K| = 11 + 9K, S_K a (4,5)-set) is still open for us. An exact solver
  (ordered SAT plus exact rational geometry, CEGAR) rediscovers 5/9 gadgets at 11 points in seconds.
  It finds **no gadget beating 5/9 with 12, 13 or 14 points**, within this class: rigid O (or one
  spare non-middle point, checked for 12 and 13), 2-point gluing with the copy's min/max attached.
  For 12 the search is complete. For 13 and 14 it uses bounded potentials. 12 and 14 are already
  impossible from the progression structure alone. Computer search, not proof-logged. 15 points was too slow for the
  exact solver. Details: `explorer/erdos757/gadgets/README.md`.
- 2026-11-25: All-K proof of the reader's 5/9 family (`explorer/erdos757/gadgets/five_ninths_all_k.py`,
  exact, computer-assisted). Counting: copies meet only in the glued pair. Base case: S_1 is a
  (4,5)-set. No mixing: no additive relation spans copies two levels apart (interval refinement
  closes at level 3). Sidon bound: transfer certificate. Hence c ≤ 5/9 checked by us for all K
  (computer-assisted, exact; internal audit; not yet in Lean).

- 2026-11-25: Lean proof of `sSup {c | IsAdmissible c} ≤ 5/9` (`Lab/Erdos757/FiveNinths.lean`, about
  1,300 lines). Same structure as the Python proof: counting (`card_S`), Sidon bound by a transfer
  argument (`sidon_bound`), and the (4,5) property via two forbidden patterns (`good_S`, `card45`),
  with a finite check of S_2 and a kernel-checked "no mixing" interval computation (`nmA`, `nmB1`,
  `nmB2`). All finite facts use `decide +kernel`; the checks are split into ~150 small pieces and
  run one at a time (`Elab.async false`) so the kernel replay stays under 7 GB.

## Dead ends
- Self-similar 2-point chain gadgets (rigid O, min/max attached) with 12, 13 or 14 points do not beat 5/9 (exact search, 2026-11-25; complete for 12, bounded potentials for 13–14; not proof-logged). Binary-tree gluing of the reader's O is worse (0.587). Random search at 15 points: best 8/13 ≈ 0.615.
- Multi-point gluing (2 or 3 shared points, any affine contraction) of the reader's O and of the Ma–Tang 14-point set: upper-estimate ratios (within-copy transfer value, ignoring cross-copy relations and (4,5)) best 5/9 and 7/12; not a proof that these gluings cannot beat 5/9; maps with overlapping shared sets skipped (2026-11-25, `explorer/erdos757/gadgets/multiglue.py`). Exact 16-point gadget search: solver too slow (first SAT call > 120 s on all 18 port choices tried).
- 2026-11-26: Claim 757-4: the Henning–Yeo Theorem 6 bound formalized (about 7,700 lines under
  `Lab/HenningYeo/`), so Ma–Tang's lower bound `9/17` is now Lean-checked with no assumption.
  Both best known bounds for #757 (9/17 ≤ c ≤ 5/9 by our own upper bound) are formal.
- 2026-11-27: New search method, attempted as a hard item, with no improvement on 5/9.
  - Method: hypergraph first. A generic point of the linear space cut out by the 3-AP relations of an
    abstract hypergraph H is a (4,5)-set whose 3-AP hypergraph is exactly H, provided no extra difference
    coincidence is forced. That is a fast exact test with no ordering or SAT (`explorer/erdos757/hyper/hsearch.py`).
    - It rediscovers f(12) = 7 in seconds, and accepts Ma–Tang's 14-point set.
  - Periodic class (`periodic.py`): vertices (period k, class i), with a fixed list of 3-AP patterns. This is
    strictly larger than the self-similar chains of PR 13: copies need not be affine images.
    - The reader's 5/9 family sits in it (w = 9, offsets {−1, 0}). Window estimates give 5/9 for it, as they should.
  - Annealing results:
    - Unseeded (w ≤ 9): ≥ 0.60.
    - Seeded from the 5/9 pattern with 10–12 classes (offsets ≤ 1, about 2 h): best 0.59.
    - Free hypergraph search, n = 20–32: ≥ 0.60.
  - Nothing below 5/9. The annealer is weak (it does not rediscover 5/9 from scratch). A stronger search,
    for example SAT over pattern choices with the realizability test as a CEGAR oracle, is the obvious next
    step. Parked.
- 2026-11-28: Idea-seat pass on the upper bound (`explorer/erdos757/IDEAS.md`). No new bound on `c`.
  - Sharper finite bound from Theorem 6 used directly: `17τ ≤ 8n − 8` for `n ≥ 4`, hence `f(20) = 12` and
    `f(22) = 13` (upper bounds from separated unions of known sets), and no (4,5)-set below 29 points has ratio
    below 5/9. Paper argument, not yet in Lean. Internal audit 2026-11-28: pass with notes (applied).
  - Two conjectures that fit all known data: **A** `9τ ≤ 3n + m` (would give `c = 5/9` exactly; tight on the 14-point
    record sets and on the 5/9 chain; holds for `n ≤ 17` given Henning–Yeo and Salavatov's computation, which we have not audited) and **B** `11τ ≤ 3n + 2m`
    (would give `c ≥ 6/11`). First open cells: `(n, m, τ) = (18, 16, 8)`, and `(25, 23, 11)`, where A and B disagree.
  - Negative tests: gluing two of the ten known 14-point blocks along a progression never gives `τ = 11`
    (15,840 gluings); gluing a 14-point and a 12-point block never gives `τ = 10` (39,758 hash classes, a partial sample).
  - New search class: chains alternating two different gadgets (`gadgets/ord_pair.py`), not covered by the
    single-gadget results. Pilot only so far.
- 2026-11-29: Claim 757-5 (burst seat 6, Lean): `17τ ≤ 8n − 8` and `f(20) = 12`, `f(22) = 13` in Lean
  (`Lab/Erdos757/EightN.lean`, `Lab/Erdos757/ExactValues.lean`). Both values were already known outside
  (hturcotte1/Erdos-757, Salavatov); the Lean proof is new. Internal audit pass (PR #276).
- 2026-11-29: Conjecture A scaffolding in Lean (`Lab/Erdos757/ConjectureA.lean`): class `C`; Conjecture A as
  `Prop`s in Card 1's set form (`ConjectureASet`) and in the strictly stronger hypergraph form over all of `C`
  (`ConjectureA`, which implies the set form via `apEdges_inC`; both open); the progression hypergraph of every
  (4,5)-set lies in `C`; and the set form already gives `sSup = 5/9` (`sSup_eq_five_ninths_of_conjectureASet`). Smallest-counterexample reductions from the
  proof notes (`explorer/erdos757/proof/README.md` §2) in `Lab/Erdos757/MinCounterexample.lean`: deletion
  (Lemma 0), removal (Lemma 0'), every vertex in a minimum transversal, degree ≤ 5, consequence 4, leaves.
  These are reductions, not progress on A itself. Internal audit pass (PR #281 v2).
- 2026-11-29: Literature pass (`explorer/erdos757/LITERATURE.md`). No new bound on `c`.
  - Conjecture B is the outside conjecture I11 (`hturcotte1/Erdos-757`, 2026-10-17), proved there for `n ≤ 27` on
    the abstract class. `f(20) = 12` and `f(22) = 13` were already obtained there and by Salavatov, so they are
    not new values; `f(23) = 14`, `f(27) = 16` (same repo) and `f(30) = 17` (Gill, Zenodo 10.5281/zenodo.24521013)
    are also known. None of this is audited by this lab.
  - Conjecture A was not found stated or refuted anywhere. Given the outside results it holds for `n ≤ 27` except
    possibly at `(n, m, τ) = (25, 23, 11)`, the new first open cell (`(18, 16, 8)` is closed). A holds for
    maximum degree 2 by Henning–Yeo (Electron. J. Combin. 2017), and follows from B whenever `7m ≤ 6n`.
- 2026-11-29: Claim 757-12 (burst seat 3): **f(25) = 15**. The cell `(n, m, τ) = (25, 23, 11)` is empty for real
  (4,5)-sets: our own window-cell engine finds exactly 6 abstract classes in class C (connected, max degree ≤ 4),
  and none is realisable (exact middle-point backtracking). Hence Conjecture A holds for all (4,5)-sets with at
  most 27 points. **Depends on** inequality B = I11 on class C for ≤ 24 vertices (≤ 27 for the A statement), an
  outside computer proof (hturcotte1/Erdos-757) not audited by us; Henning–Yeo is our Lean. Engine validated by
  reproducing all 144 published outside cell lists exactly. Details: `explorer/erdos757/cell25/README.md`.
  Internal audit pending.

- 2026-11-29: Claim 757-6 (burst seat 6, Lean): `9001/17000 ≤ sSup`, unconditional, via a reweighted Henning–Yeo
  Theorem 6 for class K (`Lab/HenningYeoK/`, `Lab/Erdos757/LowerBoundK.lean`). Small (+1/17000) but above 9/17; audit and
  novelty check pending.
- 2026-11-29: Claim 757-13 (burst seat 3): inequality B = I11 (`11τ ≤ 3n + 2m`) holds on the abstract class C for all
  `n ≤ 28`, by our own engine (`explorer/erdos757/cell25/verify_i11.py`, 59 negative-slack cells, all empty;
  every A-violating cell with n ≤ 30 other than (25,23,11) violates B, so A now holds for n ≤ 28). So
  claim 757-12 (f(25) = 15) and "Conjecture A for every (4,5)-set with at most 27 points" no longer depend on the
  outside computation; they rest on our code and our Lean Henning–Yeo. (I11 for n ≤ 27 was already claimed outside,
  hturcotte1/Erdos-757; this is an independent re-verification.) New forbidden configuration **Q8** (8 points, 6
  edges, in class C, not realisable in any order, with an exact 729-case certificate): every abstract class the
  f(25) computation rejected contains it (`explorer/erdos757/census/Q8.md`). Internal audit: pass (PR 351, merged).
- 2026-11-29: Claim 757-14 (burst seat 3): I11 holds on class C for n = 29 and n = 30 as well (8 + 7 negative-slack
  cells, all empty; `explorer/erdos757/cell25/results/verify_i11_n29.log`, `verify_i11_n30.log`). Same engine and
  same D = 3 induction as 757-13. With the (25,23,11) cell (757-12), **Conjecture A (9τ ≤ 3n + m) holds for every
  (4,5)-set with at most 30 points.** Internal audit: pass (PR 835).
- 2026-11-30: Notes 757-15 (burst seat 3): abstract versus real near-tight structures
  (`explorer/erdos757/tight/TIGHT.md`). At every A-tight cell of class C with n ≤ 23 ((14,12,6), (21,18,9), (23,21,10)),
  the realisable classes are exactly the Q8-free ones. Slack-1 cells need 8 minimal forbidden patterns, slack-2 cells 11.
  A complete census of edge-minimal forbidden patterns in C finds 1, 2, 5, 11, 100 of them on 8, 9, 10, 11, 12 points
  (all certified), so there is no short universal list. Proposed combinatorial target **A′: 9τ ≤ 3n + m on Q8-free
  members of C**, which implies rule A and holds for n ≤ 30. Internal audit: pass (PR 1363; census rerun identical for n ≤ 11).
- 2026-11-30: Notes 757-15 addendum (burst seat 3): the tight cell (28,24,12) has 56 classes in C, all containing Q8,
  so "realisable = Q8-free" holds at every A-tight cell up to 28 points (`explorer/erdos757/tight/results/tight_28_24_12.log`).
  (30,27,13) not finished (sub-cells of several million classes exceed this machine's memory). Internal audit: pass (PR 2592; the 56 classes checked independently, completeness rests on the audited engine).
- 2026-11-30: Notes 757-16 (thread "Prove Q8-free sets are achievable"): structure of a smallest counterexample to A′
  (`explorer/erdos757/aprime/README.md`). Paper lemmas: Q8 is exactly a pair of "twin" points (two points whose three
  progressions each use the same six other points); a smallest counterexample to A′ has **no cut vertex**; a leaf in it
  forces an **exactly tight structure with a leaf** two points smaller. Stronger target **T: 9τ ≤ 3n + m − [H has a
  leaf]** on Q8-free members of C reduces to (a) leafless, cut-vertex-free hypergraphs and (b) tight structures with a
  leaf. Data: over 9,401 near-tight classes, a tight class has a leaf exactly when it contains Q8; all six (25,23,11)
  violators are a tight (23,21,10) Q8 structure plus a leaf edge. Lemma 5: a leaf is removed by deleting 3 points and
  adding one edge unless every candidate edge is blocked. Theorem 6: sharper target **T\*: every connected Q8-free member
  of C other than the nine 14-point blocks has slack ≥ 1**. In a smallest counterexample to T\*, the leaf case shrinks to
  one narrow situation (slack-1 K plus a two-edge gadget); the d(a) = 3 case is impossible (pair property of the blocks).
  Lemmas toward A′, not a proof of A′. Internal audit: pass (PR 3115).
- 2026-11-30: Notes 757-17 (same thread): Theorem 7. In the leaf case of a smallest counterexample to T\*, `L = H − {u,a,b}`
  has slack exactly 6 and all 3–4 gadget points are **forced** (in no minimum transversal). So job (b) reduces to
  **Conjecture F: three attachable forced points cost slack ≥ 7**. F and the stronger F+ (`s ≥ 1 + min(2k, 6)` per
  component with `k` forced points) hold on all 6,946 connected Q8-free members of C up to 11 points, sharply. In C they
  fail because Q8's six non-twin points are all forced. Internal audit: pass (PR 3139).
- 2026-11-30: Notes 757-18 (same thread): Lemma 9 (a pendant edge `cdz` on two forced points that share no edge stays in
  Q and costs exactly 5, so `s ≥ 6`), plus reductions R1–R5 from an internal review note. Theorem 10: a connected
  counterexample to the `k ≥ 3` case of F+ has slack exactly 6. Job (b) now reduces to **Conjecture LP (leaf pair
  property)**: in a connected slack-1 member of Q with a leaf `b` in edge `bef`, every point outside `bef` shares a minimum
  transversal with `b`. LP holds at all 136 leaves of the slack-1 Q8-free classes in the near-tight log and at all leaves of connected
  slack-1 classes up to 12 points (12-point log in 757-19). Internal audit: pass (PR 3378).
- 2026-11-30: Notes 757-19 (same thread, with the internal idea seat): **Lemma 11**. In a slack-1 member of Q, a pair
  of points with no common edge and no common minimum transversal has degree sum ≤ 3. So **PAIR-E (any two points with
  no common edge are co-optimal) holds for every leafless slack-1 member**, given T\* below. PAIR-E holds on all 1,136
  near-tight slack-1 classes (up to 28 points). The leaf case of PAIR-E, LP and job (b) all reduce to **Conjecture B** plus an adjacent sub-case (open):
  a forced, pairwise non-adjacent triple whose edge is blocked from Q costs slack ≥ 7. In C the blocker is always
  sparsity. Lemma 13: Q8 minus any edge plus an alternate triple contains F₇. F and F+ are checked on all 118,969
  connected classes up to 12 points. Internal audit: pass (PR 3495).
- 2026-11-30: Notes 757-20 (`aprime/CONJB.md`, with the internal idea seat). The next layer of Conjecture B, in the
  form F3: a connected slack-6 member of Q has at most two forced points. Contents: bridge lemma, circuit lemma, bounds
  C0 and C1, and Theorems I to III. In a smallest F3 counterexample:
  - the sparsity blocker leaves only (A) a saturated 9k + 2 point shape or (B) three used doors;
  - the F₇ and Q8 blockers need at least 4 and 5 one-door links.

  Case (A) is empty at 20 points (one-point extension of the (19,16,8) cell). Hand proofs. Internal audit: pass (PR 3801; Lemmas VX and ID not audited).
- 2026-11-30: Notes 757-21 (`aprime/README.md`, Lemma 14, edge drop). Two forced points on a common edge give slack
  ≥ 7: deleting that edge keeps τ, keeps both points forced, lowers slack by 1, and Lemma 9 applies. So in an F3
  counterexample the forced points are pairwise non-adjacent, and **the adjacent sub-case of Conjecture B is closed**.
  What is left of job (b) is Conjecture B proper. Checked on every co-edged forced pair in the connected classes up to
  12 points (175,399 pairs, `edge_drop.py`); the bound 7 is sharp. Internal audit: pass (PR 3829).
- 2026-11-30: Notes 757-22 (`aprime/CASEB.md`, with the internal idea seat). Case (B) of Theorem I:
  - (B2) is dead and (B3) reduces to a tight family (B3′);
  - in (B1), Pasch dies by sparsity across the hull (Lemma SP), and the star dies by replacement (REPLACE), except
    for a tight family (S-a) and stars with collinear doors (S-b).
  - Data up to 12 points: (B1) regimes II–IV are empty; regime (I) is stars only; (S-b) has no instance.
  - Data at 20 points: no F3 counterexample with a degree-3 point v such that H+ − v is in Q.

  Left: the tight families at 9k + 2 ≥ 29 points, plus (B1) and (S-b) beyond 12 points. Internal audit: pass (PR 3833; the six-point count is heuristic only).
- 2026-11-30: Notes 757-23 (`aprime/JOBA.md`, with the internal idea seat). Job (a), the leafless case:
  - Lemma EC: every edge of a smallest counterexample is critical.
  - Lemma D2 (a degree-2 move) and D2-T (its triangle shape). On data a D2 move raises slack by exactly 1, and
    leafless D2 expansions of slack-1 parents raise τ only when they produce a block (269,216 expansions up to 12
    points; none from 17 points).
  - Theorem CUT: with F3 below, a smallest T* counterexample has no ≤ 2-edge cut. So job (a) reduces to atoms; the
    slack ≤ 1 atoms in the near-tight log stop at 14 points.
  - Negative: small local replacements never gain structurally.

  Internal audit: pass (PR 3848, at 984960036).
- 2026-11-30: Notes 757-24 (`aprime/EDGE3.md`, with the internal idea seat). Lemma EDGE3: in a smallest T*
  counterexample, an edge of three degree-2 points has τ(H) = τ(B) + 1 + t with t ∈ {1, 2}. At t = 1 the rest B is a
  regime-(I) piece (s(B) = 5 + s(H)); at t = 2, 11 ≤ s(B) ≤ 14. Conditional on GAD, t = 1 forces a T7 star. Data: the
  blocks match line by line; 3-edge-cut data for atoms of slack ≤ 2. Closes no case.

  Internal audit: pass (PR 3851).
- 2026-11-30: Notes 757-25 (`aprime/NEGATIVE.md`, with the internal idea seat). Negative results for job (a), each with a
  witness: a 21-point slack-1 atom refutes "T*1" and "ATOM-GAP"; P4 needs 7m ≥ 6n (counting); MIX(3, 6) holds up to
  11 points but fails on 30 Q8-free 17-point classes with 3 leaf-edges. Positive leftovers as data (CAP rehearsal,
  FLEX checks). No new lemma.

  Internal audit: pass (PR 3867).
- 2026-12-01: Notes 757-26 (`aprime/STRUCTURE.md`). Assembles 757-16 to 757-24 into one conditional theorem: a
  counterexample to T* least in (n, m) has n ≥ 29, is connected with no cut vertex, has every edge critical, satisfies
  EDGE3, and if it has a leaf or a partition crossed by ≤ 2 edges then F3 fails on fewer points. So given F3, it is an
  atom on ≥ 29 points. No new mathematics; not a proof of A′.

  Internal audit: pass (PR 3870). That review also serves as the recorded audit of README Theorem 6 (757-16), which
  had no recorded review on PR 3115.

- 2026-12-01: Notes 757-27 (`aprime/GAD.md`). Partial results on Conjecture GAD (regime (I) of CASEB §8.3). Proved:
  N = 3 is impossible and N = 4 is the star; the two-pair join has slack s − 4 (Lemma J). Under the unproved
  hypothesis J-Q (the joins lie in Q), slack 4 is impossible for N = 5 and N = 6 (a hand reduction to blocks plus a
  finite check, `gad_s4_blocks.py`), and slack 5 is narrowed (G4). GAD itself remains open. Also in this PR:
  `f3_hunt.py`, an F3 counterexample hunt up to 30 points that found no hit (data only; about 165,000 webs over
  300,000 steps; the 27-point slack-7 witness with 3 forced points is printed and rechecked by
  `f3_witness_check.py`).

  Internal audit: pass (PR 3879), fixes applied: G4 now assumes T* up to |R| + 4 explicitly; Lemma 8 citation and
  the u-argument in G4.3 tightened. G5 (relaxation data) and `saturated_ladder.py` were added after the review and
  are unaudited data.

- 2026-12-01: Notes 757-28 (`aprime/STARS.md`). Star account: s = def + max over star partitions of Σ(4k − 9)
  (exact), and its two-stage form for maximum degree ≤ 3. Lemma J-count (proved). Conjecture CO-OPT: in a connected
  member of Q with slack ≤ 2, every set of pairwise non-adjacent points of degree ≥ 3 lies in a minimum
  transversal. No failure on the near-tight classes to 19 points (22,544 non-trivial sets). Over all slacks to 12
  points the first failure is at slack 6 (|I| = 2). This is a regularity statement, not a step to A′ by itself.
  Idea credit: idea seat (on-call 39).

  Internal audit: pass (PR 3887).

- 2026-12-01: Notes 757-29 (`aprime/STARS.md` §6). Lemma CO-SHARP: a set of k ≥ 2 pairwise non-adjacent points
  lying in no minimum transversal has degree sum ≤ 6k + s − 10 (one better than J-count), given T* below and Fact
  P. It generalises the first bound of Lemma 11. Consequence: CO-OPT holds for triples at slack 0, and the slack-1/2
  triple cases are cut down to degree sums 9 (s = 1) and 9 or 10 (s = 2), with M − I made of blocks plus non-block
  parts of total slack 1 or 2. Data check on all classes up to 12 points: 0 violations.

  Internal audit: pass (PR 3893).

- 2026-12-01: Notes 757-30 (`aprime/GAD.md` §G6, `aprime/STARS.md` Lemma 2P). Lemma P3: three pendant edges on the
  pairs of a regime-(I) piece give a connected member of Q with three forced points and slack s + 3, so s ≥ 4 by
  Theorem 10 and F3 below, with no J-Q hypothesis. This proves the star part of GAD and narrows regime (I) to
  s ∈ {4, 5}. Lemma 2P (idea seat): in a slack-1 member, any two edge-free pairs share a minimum transversal. CO-OPT
  for triples at slack 1–2 parked.

  Internal audit: pass (PR 3895), size-range wording added.

- 2026-12-01: Notes 757-31 (`aprime/GAD.md` §G7). For slack 4 in regime (I): one join in Q already gives a
  contradiction (G7a, with the existing finite check), and sparsity can block at most one join (G7b, by
  submodularity and Lemma SP). So J-Q at slack 4 is needed only against F₇ and Q8 copies through the join point.
  The F₇ blocker shape is recorded.

  Internal audit: pass (PR 3917; G7a's finite check independently rechecked, 0 hits; two wording nits applied).
- 2026-12-01: Notes 757-32 (`aprime/GAD.md` §G8, idea credit: the idea seat). The tripod R⁺⁺ = R + three pendant
  edges z_i ∪ P_i + the edge z1z2z3 has τ + 2 and slack s − 5. For N ≥ 5 it lies in Q: sparsity needs exactly
  Lemma SP; F₇ and Q8 cannot use the tripod edge. So regime (I) needs s ≥ 5, and at s = 5 the tripod is a 14-point
  block. A finite check over the blocks (`gad_tripod_blocks.py`) shows that every edge of a block with three
  degree-2 points has a star as its link pairs. So **regime (I) is the star only** in the hull setting. This is what
  CASEB §10.4 needed GAD for. It also makes J-Q and the F₇/Q8 blockers of §G7 unnecessary.

  Internal audit: pass (PR 3920; finite check rerun independently, T1/T2 also sanity-checked on all regime-(I)
  gadgets up to 8 points; the bound s ≤ 5 is inherited from CASEB §8.3; nits applied).
- 2026-12-01: Notes 757-33 (`aprime/GAD.md` §G9). The tripod on a regime-(I) star R is in Q exactly when the three
  outer points x1x2x3 are not an edge of R. Without that edge, s(R) = 5 and R is a block minus an all-degree-2
  edge. So s(R) = 4 needs x1x2x3 to be an edge. With collinear doors, that edge would make F₇ in L, so **(S-b) at
  s(R) = 4 is dead**. At s(R) = 5, L contains a whole block with the door edge as its tripod edge.

  Internal audit: pass (PR 3921; the F₇ characterisation was rechecked on all 272 star gadgets up to 8 points; one nit applied).
- 2026-12-01: Notes 757-34 (`aprime/DOORS.md`, idea credit: the idea seat suggested the tripod here). The door
  accounting of CONJB Parts II/III (F₇ and Q8 blockers, one-door links) is solved exactly by an integer-feasibility
  check (`conjb_doorlp.py`) over all door sets and piece splits, using only proved per-piece constraints (leaf
  gadgets, forced-point bounds, Lemma BR), plus hand proofs of the two headline cases.
  - **Q8 with t = 5 links is dead**, with no new gadget.
  - **F₇ with t = 4 links is dead** using the tripod. This needs H⁺ sparse, which is CONJB's convention that F₇ is
    the only obstruction.
  - At t = 5 and t = 6 only a single outside piece carrying all links survives. Its slack is 3 or 12 (F₇, t = 5),
    one of 0–2, 8–11, 17–20 (F₇, t = 6), or 7 or 16 (Q8, t = 6).

  Internal audit: pass (PR 3925; solver re-encoded independently in z3 with matching survivors and slacks; open-list
  entry "F₇/Q8 copy with a sparsity circuit, P ⊆ S0" added; one wording fix applied).
- 2026-12-01: Notes 757-34b (`aprime/DOORS.md` §6, idea credit: the idea seat, Lemma LG). The leaf-graph gadget
  generalises the leaves and the tripod: any linear, sparse, maximum-degree-2 3-graph G on the leaves. It is added to
  the exact check (`conjb_doorlp.py lg`). No further case dies. The F₇ t = 6 single-piece slacks narrow to
  {1, 2, 10, 11, 19, 20}.

  Internal audit: pass (PR 3929; Lemma LG rechecked by hand, leaf-graph counts 1/4/25/270 and all survivors and slacks reproduced by an independent re-encoding). The survivor-profile data (`conjb_doorlp_witness.py`) was rechecked in a second review; one wording fix applied (at F₇ t = 5, s = 12 not every link need be pair-forced).
- 2026-12-01: Notes 757-34c (`aprime/DOORS.md` §7, idea credit: the idea seat, Lemmas MX1 and MX2, on-call 43). The
  mixed case, an F₇/Q8 copy together with the sparsity circuit of H⁺ with P ⊆ S0: there are at least 3 circuit
  links (MX1), and a tripod or LG gadget can fail sparsity only if every circuit link lies in a G-tight leaf set
  (MX2). The exact check rerun with an unknown circuit set (`conjb_doorlp.py tripod mixed`, `lg mixed`) gives the
  same survivors and slacks as the sparse case. So the one-door F₇/Q8 conclusions of 757-34/34b no longer assume H⁺
  sparse when its circuit contains P. Data only, same PR: `conjb_caseA_anneal.py` (case (A) anneal; at 29 points
  τ ≤ 11 found, 12 = 4k not reached; at 20 points 224 pairwise non-isomorphic τ = 8 circuits, structurally diverse).

  Internal audit: pass (PR 3969; MX1 and MX2 rechecked, mixed rerun reproduced by an independent encoding, all anneal states rechecked: circuit, linear, F₇/Q8-free, stated τ, pairwise non-isomorphic).
- 2026-12-01: Notes 757-34d (data and one refutation). (1) `aprime/DOORS.md` §8, LG+U (idea seat's suggestion):
  gadgets with one or two extra new points, admitted only if no F₇/Q8 copy through them can exist for any R and any
  choice of pairs (`conjb_doorlp_lgu.py`). Every single-piece survivor stays feasible at every slack. So the survivors
  need the geometry of the pairs. (2) The idea seat's Conjecture M3 (9τ_X ≤ 3n + m + Σ_X (2d − 3)) is FALSE: a
  17-point slack-2 member of Q with three pairwise non-adjacent leaves (`m3_check.py`). It holds on all 118,969
  members up to 12 points. The leaf-weight-0 variant has no counterexample in the near-tight file up to 19 points or
  in 135 leaf-merged hosts. M3 is the OUT form of MIX at w2 = 3, refuted on the same 30 classes in 757-25
  (`NEGATIVE.md` §5); M3′ is recorded there as an open conjecture.

  Internal audit: pass (PR 3989; LG+U survivor profiles rechecked with independent code, Γ counts and potential-copy
  test matched; M3 violators confirmed and matched one-to-one with the MIX classes; two cosmetic nits, no effect).
- 2026-12-01: Notes 757-35 (`aprime/GAD.md` §G10, finite check, a negative result). For the collinear-door stars
  (S-b) at piece slack 5, no replacement gadget on the doors plus at most 10 new points (keeping the door edge and
  the exact door profile) satisfies the value bound and the local Q conditions. Hand cases plus CP-SAT
  (`conjb_sb_gadget.py`) and an exhaustive search over door-free parts up to isomorphism (`conjb_sb_replace.py`).
  At 9 new points, 31 candidates have the right profile and value; all fail sparsity on a set holding all three
  doors, by one edge. So a local exchange cannot remove (S-b); it needs the rest of L.

  Internal audit: pass (PR 3991; hand cases and necessity of the local conditions checked; both scripts reread and
  rerun; own brute force for P ≤ 5 agrees; fix applied: all small cases now also run exhaustively, since the (8, 3)
  CP-SAT run is borderline at its time limit; nits on the edge cap and b = 0 applied).
- 2026-12-01: Notes 757-36 (`aprime/GAD.md` §G11, a hand proof). **The collinear-door stars (S-b) are dead at piece
  slack 5**, so at every slack (G9 did 4). The exact formula forces s(Z) = −1 on the hull circuit and
  τ_Z(d_i, d_j) ≥ τ(Z) + 1 for each pair of doors. Then Y0 = Z − d1d2d3 has slack 7, and deleting the two other
  edges at a pair of doors leaves a member of Q with slack −1, or else gives a too-small transversal through the
  pair. This uses the hull side, as G10 said it must. Only (S-a) is left among the star cases.

  Internal audit: pass (PR 3994; Step 1 rechecked against CONJB's exact formula and C0, Y0 ∈ Q via the unique
  circuit, pair argument checked; nit applied: why W has c − 1 points, by Lemma CI).
- 2026-12-01: Notes 757-37 (`aprime/GAD.md` §G12, a hand proof plus a data check; idea credit: the idea seat chose
  (S-a) and suggested deleting door edges on the hull side). **The star family (S-a) is dead.** Lemma D2: if the
  three doors of the hull circuit Z are not collinear, some pair has a_ij ≥ −8 (delete the two doors and their
  edges, then apply (S1); when all three pairs share edges, the third door becomes isolated). A regime-(I) piece
  needs a_ij ≤ −5 − s(R) for every pair, so s(R) ≤ 3, while (S-a) has s(R) = 4. Data: 5,740 circuits up to 11
  points, no exception (`gad_d2_check.py`). With 757-33 and 757-36, no star case is left.

  Internal audit: pass (PR 3995; D2 checked by hand and the data rerun; wording fix applied: the twelve circuits
  with a pair at −10 have W_ij ≅ F₇ and lie outside the setting, so "every pair ≥ −8" is open, not refuted).
- 2026-12-01: Notes 757-38 (`aprime/GAD.md` §G13, a hand proof; idea credit: the idea seat checked the profile and
  gave the count). **The tight family (B3′) is dead.** For D'' = {d1, d3} both links are covered, so the exact formula
  gives a_13 ≤ −10. Deleting d1, d3 and their k ≥ 3 edges from the hull circuit leaves a member of Q, so
  a_13 ≥ s(W) + k − 12 ≥ −9. Of the tight families of Theorem I, only (A) is left.

  Internal audit: pass (PR 3996; profile and direct count rechecked, W ∈ Q and the arithmetic checked; independent
  data: in all 5,352 F₇/Q8-free circuits with three doors up to 11 points every door pair has a_ij ≥ −6; optional
  nit applied).
- 2026-12-01: Notes 757-39 (`aprime/DOORS.md` §9, data with proved constraints; idea credit: the idea seat chose
  two-door links). The F₇/Q8 door accounting with two-door links {p, q, y} (`conjb_doorlp2.py`): pendant-edge
  gadget at y (weight 7), Lemma BR(b) for one-link pieces, and a new Fact P constraint (a slack-0 piece has
  c(U) = 0 for |U| ≤ 2). Of 1,159 F₇ and 1,865 Q8 placements with at least one two-door link, 14 and 6 survive, and
  every survivor is a single piece through all six doors. Tripod/LG and the mixed case are not yet applied.

  Internal audit: pass (PR 3997; all constraints checked by hand; counts and the 20 survivors reproduced by an
  independent encoding; the boundary case n(R_V) + 1 = |L| checked to change nothing; nit applied).
- 2026-12-01: Notes 757-40 (`aprime/GAD.md` §G14, a finite accounting check). **Case (B1) of Theorem I is dead**,
  in all regimes and for every hull size. Hull constraints (C0, C1, the pair counts of G11–G13, Lemma D2) and piece constraints
  ((c), (V), (FP), the tripod for collinear doors) leave no profile (`gad_b1_acct.py`, plain enumeration). New
  Lemma OUT: in R_V, the pair of a link k outside V is forced when every cover through it costs more than c(V). It
  kills the last non-collinear profile (s = 7, all pairs forced). At c = 14 (C1 relaxed to −4) one profile is
  left, and it needs Z − d to be a block at every door; `gad_b1_c14.py` shows no such circuit exists over the ten
  blocks. This replaces the 12-point data for regimes II–IV.

  Internal audit: pass (PR 3999; hull and piece constraints checked against their sources, Lemma OUT proved,
  independent enumeration matches all counts incl. c = 14; fix applied: tripod in Q argued for every pair shape).
- 2026-12-01: Notes 757-41 (`aprime/DOORS.md` §10). **Lemma CG**: with a single outside piece and t links,
  s(R) ≡ −2 − W(F) − t (mod 9), because every term of the exact formula is congruent to W(F) + s + t and the maximum
  is exactly −2. This removes the F₇ t = 6 slacks 1, 10, 19, so what is left is F₇ t = 5 {3, 12}, F₇ t = 6 {2, 11, 20}
  and Q8 {7, 16}. Data: sub-webs R + links + part of L[P] = F − efx (in Q by heredity), with X forced in L, kill nothing
  beyond CG at any position of efx (`conjb_doorlp_sub.py`). Realisation test R-1 (data, necessary conditions only; `conjb_r1_realise.py`): no Q8-free
  slack-1/2 class in the near-tight list (connected, slack 2 up to 17 points, slack 1 up to 19) carries six pairs
  meeting the hull conditions for F₇ t = 6. Idea credit: the internal idea seat proposed sub-webs and R-1.

  Internal audit: pass (PR 4005; CG proof checked, incl. the mixed case; sub-web and R-1 runs reproduced, R-1
  independently re-implemented on all classes up to 12 points; fix applied: full sub-web log regenerated).
- 2026-12-01: Notes 757-42 (`aprime/DOORS.md` §11, data only, necessary conditions). Realisation tests for every
  smallest single-piece survivor: R-2 (hard triples of pairs get rarer as slack-2 webs grow: ≤ 4 among six pairs from
  15 points on), R-3 (disconnected R: block + slack-2 / slack-1 class, two slack-1 classes, all ≤ 10-point
  components: no hits), R-4 (all 118,969 classes up to 12 points: no web carries the pairs for F₇ t = 5 at s = 3 or Q8
  at s = 7). Recorded as Conjecture HT and siblings. Idea credit: the internal idea seat proposed R-2 to R-4.

  Internal audit: pass (PR 4013; R-2, R-3 and the R-1 refactor rerun exactly, R-4 rerun up to 11 points; all data or conjecture, labelled as such).
- 2026-12-01: Notes 757-43 (`aprime/DOORS.md` §12). **Lemma K2: caveat (K2) of CONJB never fails.** If H⁺ − v were a
  union of b blocks, sparsity of L lets each block take at most two edges at v, Hall plus Fact P cover all edges at v
  with block minimum transversals, so τ(H⁺) = 6b and s(H⁺) > 0. Hence (Lemma XD) points of X have degree ≤ 3 in H⁺.
  Mixed F₇/Q8 obstructions: of the 35 shapes of two copies through efx (`conjb_mixed_cores.py`), 31 put degree ≥ 4 on
  an efx point and die by XD; of the four left, the two 10-point cores die by Lemma V at a degree-4 point lying in
  every obstruction (no third copy fits, `conjb_mixed_four.py`); the 9-point Q8+Q8 core dies by door accounting with
  the pair caps of Lemma V2 (`conjb_mixed_q8q8.py`). Left: the F₇+F₇ core on 11 points.

  Internal audit: pass (PR 4027; K2 and XD checked line by line, the 114 labelled unions and 4 classes reproduced by an
  independent enumeration, the degree-4 kill confirmed on all 96 labelled 10-point unions; the q8q8 forced count was
  then tightened to one point per door, same result).
- 2026-12-02: Notes 757-44 (`aprime/DOORS.md` §13–§14). **Lemma MX3:** if H⁺ has one F₇/Q8 copy on P and its
  sparsity circuit on S0 with P ⊄ S0, then P ∩ S0 = X, the copy is an F₇ with efx off its centre, X is saturated
  (degree 3: two copy edges and one circuit edge), and S0 − X is tight. Data: door accounting with links bundled per
  door (`conjb_mixed_f7f7.py`, `conjb_mixed_copycirc.py`; exact formula, (V) in real-door and small leaf form, sub-webs
  of L, point deletions with the exact τ drop) leaves survivors for the 11-point F₇+F₇ core (sparse and circuit
  cases) and for copy + circuit with P ⊄ S0. Both cases stay open. An earlier "infeasible" came from a script bug
  (a variable overwritten); the in-house Auditor caught it and the claim was withdrawn before merge. Idea credit: the
  internal idea seat proposed the sub-web families and the (MT) dichotomy.

  Internal audit: pass (PR 4029 re-review; MX3 checked line by line and by an independent enumeration, the degree cap
  via {x, d} confirmed, the copycirc survivor reproduced; the first version's kill claims were withdrawn after the
  Auditor found the overwritten minimum).
- 2026-12-02: Notes 757-45 (`aprime/DOORS.md` §15, data). Hard-triple census on the slack-2 classes (15, 17 points;
  idea seat's HT-1/2/4, `conjb_ht_census.py`): shapes (prism 10,202, F₇-minus-a-line 3,832, other 1,404 at 17 points),
  every hard triple lies in a set Y with e[Y] − |Y| ≥ −3 and |Y| ≤ 10, and hard triples sharing two pairs share that
  set, so the idea seat's band argument is dead as stated. The 11-point F₇+F₇ core with 14-point blocks split off
  (sparse case): s = 0 dies, s ≥ 1 survives; still open.

  Internal audit: pass (PR 4033; all three census logs reproduced, an independent count agrees, s = 0 and the s = 4
  survivor confirmed).
- 2026-12-02: Notes 757-46. `aprime/README.md` open-items list consolidated: one place that says what of the F3
  attack is closed (with PRs) and what is left, each open item with what was tried and why it stopped. Data: point
  deletions with the exact τ drop added to the single-copy accounting kill none of the 35 F₇ and 6 Q8 cases
  (`conjb_doorlp_del.py`). `DOORS.md` §15: the free-block-links step now covers links that straddle two blocks (Hall
  with capacity 2, as in Lemma K2), following the Auditor's caveat.
  `DOORS.md` §16, Lemma B0: in the copy + circuit case (§14) the outside has slack s ≥ 1. At s = 0 the outside is a
  union of blocks, S1 sits in one block B, links inside P ∪ W number at most 2|W| + [B ∈ W], and Hall (capacity 3 at
  B, 2 elsewhere) gives B exactly the three X pair demands; no block has a hard set of three pair demands
  (`conjb_block_demands.py`), so every C is 0 and D = ∅ breaks the exact formula. Model check:
  `results/conjb_mixed_copycirc_blocks0.log`.
  `DOORS.md` §17, Lemma BP: in the same case, if no link joins a block to a non-block piece, the outside has no
  blocks (delete all blocks: τ drops by exactly 6 per block, so L minus the blocks has slack 6 − (links to blocks)
  with e, f, x forced, and (S2) forces that number to 0). Data: the per-piece cost bounds alone leave survivors at
  s = 1, 2, 3 (`results/conjb_mixed_copycirc_pieces.log`).

  Internal audit: pass (PR 4034; §15 Hall fix, Lemma B0 and Lemma BP checked, runs reproduced; two wording fixes applied).

- 2026-12-02: Notes 757-47 (data). `aprime/DOORS.md` §18: realisation test for the copy + circuit case with one
  outside piece (`conjb_copycirc_realise.py`, log `results/conjb_copycirc_realise_10.log`). Exact formulas for H⁺ and
  L, forced 1, 3, 5, (V) and linearity rule out 22 of 35 door patterns at s = 1 (t = 7) and 3 of 20 at s = 2 (t = 6)
  for any piece; no realisation on connected slack-1 (6) or slack-2 (73) classes up to 10 points. Evidence only.

  Internal audit: pass (PR 4040; logs reproduced, bounds-only counts checked independently; L-formula wording fixed).

- 2026-12-02: Notes 757-48. `aprime/DOORS.md` §19, Lemma BP2: in the sparse 11-point F₇+F₇ core, if no link joins a
  block to a non-block piece, the outside has no blocks; and every block meeting a link carries at least 3 links. Same
  proof as Lemma BP (§17), with the count λ(W) ≤ 2|W| of §15. The circuit case of the core is not covered.

  Internal audit: pass (PR 4048; sparsity count, Hall step and slack bookkeeping checked; no fixes).

- 2026-12-02: Notes 757-49. `aprime/DOORS.md` §20, Lemma SZ (count from the idea seat, made exact): with one
  connected outside piece N and no blocks, the link count against sparsity (t ≤ n − e + 1 for copy + circuit, t ≤ n − e
  for the sparse F₇+F₇ core) plus Henning–Yeo Theorem 6 (17τ ≤ 4n + 4e) give n ≥ (19k − 17s)/4: at least 25 / 16 points
  (copy + circuit, s = 1 / 2) and 39 / 30 / 21 / 12 (core, s = 1..4). This also shows the §18 test up to 10 points
  was vacuous (stated in §20).

  Internal audit: pass (PR 4051; §20, README rewrite and ledger checked; two optional wording nits applied).

- 2026-12-02: Notes 757-50 (data). `aprime/ATOM3.md`: a CUT2-style profile analysis of 3-edge cuts in a smallest T*
  counterexample (`atom3_profiles.py`, `atom3_census.py`, `atom3_phi.py`; logs `results/atom3_*.log`). 9,934 profiles
  survive the local lemmas. A census of profiles realised by small sides (7,283 classes) leaves 474 survivors if
  unrealised profiles need slack ≥ 8, and 160 (all at s(H) = 0) if they are impossible. So 3-edge cuts reduce to F3-type
  "high cost needs high slack" statements. Not a proof.

  Internal audit: pass (PR 4056; wording fixes applied: "reduces to", s(H) = −1 with G0, limits on representative deletion and the UNSEEN cap, census command logged).
- 2026-12-02: Notes 757-51 (hand argument). `aprime/ATOM3.md` §5, Lemma STAR3: the 160 survivors above are a single
  profile pair (the EDGE3 shape, a pencil across the cut). A disconnected gadget G0 (slack 4) that the census missed
  moves them to s(H) = −1. Swapping either side for its gadget (G0 or a single edge) shows that a smallest T*
  counterexample with this cut has s ≥ −1 and is either an EDGE3 configuration or a 14-point block with one piece blown
  up. Checks in `atom3_star.py` (log `results/atom3_star.log`).

  Internal audit: pass (PR 4056; checked by hand, block fact re-run independently; note that blocks.py holds ten sets, MT ≅ S5).
- 2026-12-02: Notes 757-52 (hand argument plus block check). `aprime/ATOM3.md` §6, Lemma STAR3+: in the blown-up-block
  cases of STAR3, H keeps a second edge of three degree-2 points (EDGE3 again), except blow-ups of the single
  all-degree-2 edge of S5 (≅ MT) or S8. Check: `atom3_star.py` (log `results/atom3_star.log`).

  Internal audit: pass (PR 4126; pencil clause added; block list re-derived independently).
- 2026-12-02: Notes 757-53 (hand argument, uses F3). `aprime/ATOM3.md` §7, Lemma BLOW: case (B1) of STAR3 (a block
  with its all-degree-2 edge g blown up into a slack-1 piece K ≠ g) is impossible for every block. Steps: deleting two
  of g's points bounds their degree sum by 4 (Fact P routing); the B/K′ cut formula forces each to have exactly one
  more edge; the three outer pairs are then forced in K′ at slack 6, against F3. So STAR3's leftover is EDGE3 alone.

  Internal audit: pass (PR 4154; all four steps checked by hand; K′ keeps isolated points, wording fixed).
- 2026-12-02: Notes 757-54 (hand argument, uses F3). `aprime/ATOM3.md` §8. GAD's tripod proof (G8) does not transfer to
  EDGE3 in an atom, because the tripod web is H itself. Lemma E4: in the star leftover with s(H) = −1, H is a slack-7 web
  M′ with forced triple a, b, c, plus a 7-point gadget (triangle x1x2a, x1x3b, x2x3c, pencil, g). Either two of a, b, c
  are adjacent, or M′ + abc ∉ Q: Conjecture B at equality. On the way: PAIR-E holds under F3 (Lemmas 11, 12). The case
  s(H) = 0 is open.

  Internal audit: pass (PR 4164; all five steps checked by hand; Reading now says an equality characterisation of Conjecture B is needed, not B itself; regime (I) defined).
- 2026-12-02: Notes 757-55 (hand argument). `aprime/ATOM3.md` §9: EDGE3 star case at s(H) = 0. With hub degree 2 it is
  impossible (Fact P routing, else a 1-edge cut or n = 18). With hub degree 0, the key step (the other two x's are
  forced in M − x_i, then Lemmas 9 and 14) gives d_i ≤ 2, or ≤ 1 when the other two share an edge. That kills a
  triangle or two edges among the x's. What is left is hub degree 1, and hub degree 0 with at most one edge among the
  x's (forced structures at slack 5 to 8).

  Internal audit: pass (PR 4181; wording nits applied: split y-pair is still a 1-edge cut, Δ = 0 excluded).
- 2026-12-02: Notes 757-56 (reformulation and data, no proof). `aprime/ATOM3.md` §10: in the EDGE3 star case at
  s(H) = 0 with hub degree 1, this is exactly the block case (11 of 12 block edges). It suffices that HT5 holds: every
  connected slack-1 web with points x1, x2, x3, p, q of the stated kind has at most 24 points. Facts from the idea seat
  (EC on ypq, M connected, PAIR-E in M under F3) are included. Data: up to 11 points the only such webs are 10-point
  block remnants (`atom3_hub1.py`, `atom3_ht5.py`).

  Internal audit: pass as a reformulation (PR 4190; "equivalent" corrected to "suffices", HT5′ noted, usage check added).
- 2026-12-02: Notes 757-57 (data and a sharper target, no proof). `aprime/ATOM3.md` §11: on the slack-1 cells of the
  near-tight catalogue, HT5 webs exist at 12 and 19 points (not only 10-point block remnants), but in all 219 such
  configurations the five points lie in a 12-point tight set, so adding the EDGE3 gadget breaks sparsity
  (`atom3_ht5_sparse.py`). For an HT5 web the gadget always gives s(H) = 0, so the hub-degree-1 case needs an HT5 web
  whose extension is in Q and is an atom, on ≥ 29 points. New target HT5″: on ≥ 25 points every HT5 configuration lies
  in a tight set. Data stops at 19 points; the 12-point cases are trivially tight.

  Internal audit: pass as data plus a sharper target (PR 4193; heading softened, MONO-BAD side check marked unaudited,
  ledger matched to §11). Revised in 757-60: counts now include Q8-free MONO-BAD classes
  (12 points: 87 classes, 187 configurations; conclusion unchanged).
- 2026-12-02: Notes 757-60 (data only). `aprime/ATOM3.md` §12: over the slack-2 cells of the near-tight catalogue
  (7,346 Q8-free connected classes up to 17 points, realisable or not), the §9(b) residue triples (pairwise in no common minimum transversal,
  each in one, not an edge) occur exactly once: a 10-point class with e2 = 1, degrees (1, 2, 2), whose gadget extension
  is a 14-point block (isomorphic to S1). No e2 = 0 triple. Connected classes only; data stops at 17 points (`atom3_res9.py`). Also widens 757-57's data to all Q8-free classes.

  Internal audit: pass as data (PR 4202; REAL filter dropped in both scripts, renumbered from 757-59).
- 2026-12-03: Notes 757-65 (data only). `aprime/ATOM3.md` §11 addendum: in all 32 HT5 configurations at 19 points the
  12-point tight set holding the five points is a slack-1 (12,10,5) web joined to the rest of M by exactly 2 edges, so
  the extension H also has a 2-edge cut and is not an atom (`atom3_ht5_cut.py`). Any ≤ 2-edge cut of M with all five
  points on one side carries over to H. The 12-point examples fail only the tight-set condition.

  Internal audit: pass as data (PR 4219; wording fixed: 19-point examples fail both, 12-point ones the tight-set one).
- 2026-12-03: Notes 757-69 (data only; Sonnet seat 36). `aprime/ATOM3.md` §11: over all 25,589 Q8-free classes of the
  slack-1 cell (21,19,9) with D = 5 (34,831 classes in all, 9,242 contain Q8), 544 classes carry HT5, 1,088 configurations;
  every one has its five points in a 12-point tight set Z (τ(Z) = 5, slack 1), so HT5″ holds on all data up to 21 points.
  The 2-edge-cut pattern of 757-65 does not persist: for the first-found Z, 568 configurations have 2 leaving edges, 240
  have 3, 280 have 4. The same script on (19,16,8,5) reproduces the near-tight catalogue figures (54 Q8, 16 classes, 32
  configurations, size 12). Scripts and log: `aprime/atom3_ht5_21.py`, `aprime/results/atom3_ht5_21.log`.
- 2026-12-04: Claim 757-74: `17/32 ≤ sSup`, unconditional. The 757-6 proof with weights (32, 8, 7, 1, 3) in place of
  (17000, 4009, 3990, 983, 1021); no step of the Lean proof fails and both witness-table families regenerate. The
  weights were suggested by an external AI review of the repository (Gemini). The follow-up suggestion 8/15 at
  (15, 4, 3, 0, 2) is not a change of constants (`explorer/erdos757/proof/perturbed-hy/reweight/README.md`).
  Internal audit: pass (PR 4597); merged.
- 2026-12-04: The 8/15 reweighting (weights `15 τ ≤ 4n + 3m`, strict slack 2, from an external AI review (Gemini)) is parked. Its three failing Claim 4 steps are one deletion that is short by 1/15. A stronger induction (every connected graph with ≥ 2 edges has 1 unit to spare) would close them, but it is false in class K: the 9-point example X9 is exactly tight. Local case tables do not converge either. Notes and checks: `explorer/erdos757/proof/perturbed-hy/eight-fifteenths/`.
- 2026-12-05: 8/15 was proved first by Amin Ouahchi (preprint Dec 1, 2026, inequality `15 τ ≤ 3n + 4m + 2c` for linear F7-free hypergraphs; Lean on Palomar, PALOMAR-2026-12-05-000021; not checked by us). Our class-K route is closed; round-3 notes (17/32 trick, joint-induction plan, computer checks) are in §7 of `explorer/erdos757/proof/perturbed-hy/eight-fifteenths/README.md`.
