# Audit log

Internal audits by the lab's in-house Auditor (Claude, Opus 5.5, in a thread kept separate from the
prover threads). An internal audit is the CONTRIBUTING.md "Auditor who did not write it" check, done
in-house. **Outside review is still welcome**: anyone may re-run `audit/` or challenge a verdict.

Verdicts: **pass** (claim and statement hold), **pass with notes**, **fail**, **not auditable** (no
certificate to check).

---

## 2026-11-29 · PR #7 (cached CI, incremental kernel replay on PRs) · **pass with notes**

Auditor: separate in-house Claude session (Opus 5.5), not the PR author.
- The skip key holds up. A module skips leanchecker only if Lake's depHash (source, transitive
  imports, toolchain, options) and its .olean SHA-256 both match a record written after a passing
  replay. A missing trace means a full replay and no record. Script failures stop CI (fail-safe).
- `KERNEL_REPLAY` gives incremental for PRs and for a manual run with full_replay off, and full for
  pushes to main and a manual run with full_replay on.
- Finding (fixed in this PR): PR runs used to save caches, so a PR could plant replay records that
  its own later runs would trust. Now only pushes to main save caches, and only after a passing full
  replay.
- Note: a PR can still change the workflow file itself, as with any CI. Reviewers must read changes
  to `.github/` and `scripts/` by hand. Every push to main replays all modules from scratch, so main
  stays fully checked.

---

## 2026-11-25 · Claim 757-1 (Erdős #757 upper bound, PR #4, main 013420f) · **pass with notes**

**Statement fidelity.**
- erdosproblems.com/757: finite A ⊂ ℝ, every 4-subset B has |B − B| ≥ 11, best c with a Sidon subset
  of size ≥ c|A|. Upstream `Erdos757.IsAdmissible` (formal-conjectures 9097e2f) says exactly this,
  quantified over every finite `A : Set ℝ`. |B − B| = 1 + 2·(number of distinct positive differences),
  so `11 ≤ (B - B).ncard` is "at least 5 distinct positive differences". Checked by enumeration too.
- `IsSidon` (FormalConjecturesForMathlib/Combinatorics/Basic.lean) is the sum form
  i₁ + i₂ = j₁ + j₂ → {i₁,i₂} = {j₁,j₂}, including i₁ = i₂. That is the standard Sidon notion.
- Junk values: `sSup` on ℝ returns 0 for empty or unbounded sets. Not an issue here: the set is
  nonempty (c = 0) and bounded (c ≤ 1 via a one-point A), and our proof bounds every element by 7/12
  with `Real.sSup_le`, so it does not exploit junk values.
- "Every n" vs asymptotic reading: the Lean statement takes inf over all finite sets. By Ma–Tang
  (arXiv:2602.23282, Prop. 3.7, subadditivity) inf_n f(n)/n = lim f(n)/n, so the two readings agree
  and a single finite witness is a legitimate upper bound.
- `OpenProblemsLab.E757.erdos_757_upperBound` has the same type as upstream
  `erdos_757.variants.upperBound` (textual copy, same vacuous `{A : Set ℝ}` binder, no local
  shadowing of `IsAdmissible`).

**Proof.** CI on main 013420f: build, no sorry, axioms `[propext, Classical.choice, Quot.sound]` for
both theorems, leanchecker passes (run 45625045247). The witness was rechecked by the Auditor's own
script `audit/erdos757_check.py` (bitmask enumeration, difference-form Sidon test, cross-checked
against the sum form on all 4096 subsets): all 495 four-subsets pass, largest Sidon subset is 7
(e.g. {92, 95, 107, 184, 188, 190, 238}), exactly the 10 listed 3-APs exist.

**Notes (non-blocking).**
1. Tie the wrapper to upstream by type, so a future upstream edit cannot silently diverge:
   `example : type_of% @Erdos757.erdos_757.variants.upperBound := @erdos_757_upperBound`.
2. Stronger target with the same method: Ma–Tang's 14-point set
   {0,136,200,243,246,249,272,286,298,323,400,528,596,1056} has largest Sidon subset 8, giving
   sSup ≤ 4/7, the best known upper bound. A Lean proof of that would match the literature.
3. For the lower bound `1/2 < sSup`: the Lean statement needs a bound for every finite A, not only
   large n. Either use a bound valid for all n (Tao's page 5b quotes h(A) ≥ n − ⌊(8n−6)/17⌋ from Ma–Tang
   Lemma 2.4 + Henning–Yeo, not yet checked by us) or formalise the subadditivity step.
4. CI runs `lake update` even though `lake-manifest.json` is committed; dropping it would make builds
   use the pinned manifest exactly.

---

## 2026-11-25 · Claim 757-2 (Erdős #757 `sSup ≤ 4/7`, PR #7) · **pass**

**Statement.** `OpenProblemsLab.E757.FourSevenths.sSup_le_four_sevenths : sSup {c : ℝ | IsAdmissible c} ≤ 4 / 7`
uses upstream `Erdos757.IsAdmissible` and `IsSidon`, with no local shadowing. Fidelity of those
definitions, and why one finite witness is a legitimate upper bound, are covered in the 757-1 entry.
`≤ 4/7` is exactly Ma–Tang's (arXiv:2602.23282) bound. There is no reliance on `sSup` junk values.

**Witness.** `audit/erdos757_check_n14.py` (Auditor's own, independent of `check_n14.py`): all 1001
four-subsets pass, largest Sidon subset is 8 (e.g. {0, 136, 200, 243, 246, 298, 323, 528}), exactly
the 12 listed 3-APs.

**Proof.** Read in full. The `powersetCard_succ_insert` split (A₀ = insert 0 (insert 136 A₂)) covers all
4- and 9-subsets. The rest is the 757-1 argument. The new theorem is in `scripts/Axioms.lean`. Pass
conditional on green CI for PR #7 (build, no sorry, standard axioms, leanchecker).

Nit raised on the PR: the ledger's "upper side fully formalized" should read "best known upper bound formalized".

---

## 2026-11-25 · PR #10 (novelty check, reader's 5/9 family for #757) · **pass, conditional on one rewording**

**5/9 family (erdosproblemaday.com reader submission 7bkzb8).** I rechecked it independently with
`audit/erdos757_five_ninths.py`. The test uses the literal |B − B| ≥ 11 on every 4-subset and sum-form Sidon,
on sets scaled to integers. The largest Sidon subset comes from HiGHS MILP, a different solver from the PR's CP-SAT.
Results: S_K is a (4,5)-set with |S_K| = 11 + 9K and h = 7 + 5K for K = 0..8. K = 6 gives 37/65 < 4/7 and
K = 8 gives 47/83 ≈ 0.5663. **Verified by us: c ≤ 47/83.** The limit c ≤ 5/9 needs the claim for every K,
which rests on the site's all-depth argument (level/fixed-point lemma plus transfer matrix). AI referees
reviewed that argument and we have not checked it. Required rewording: say "5/9 claimed, 47/83 verified" in place of "the open window is 9/17 ≤ c ≤ 5/9".

**Novelty.** Fair. The 757-1/757-2 "very likely first complete Lean proofs" claim is supported by my spot checks:
formal-conjectures main still has `sorry`, and teorth `problems.yaml` lists #757 as `unformalized`. The upstream PR states
are on the novelty thread's word. "C37-1 not a first" is also fair (nit: Koshta's certificate is the original proof, not an alternative one).

**Planning note.** A Lean proof of ≤ 37/65 cannot use the enumeration method of 757-1/757-2 (C(65,38) ≈ 10^18
subsets). It needs the structured argument.

---

## 2026-11-25 · PR #13 (5/9 transfer certificate, gadget search) · **pass, conditional on two rewordings**

**Transfer certificate (`explorer/erdos757/gadgets/transfer_certificate.py`).** The telescoping is correct, and
the state conventions match, because φ is increasing with φ(a)=p and φ(b)=q. I reproduced it independently with
`audit/erdos757_five_ninths_transfer.py`: W = [[5,6,6,6],[4,5,5,5],[4,5,5,5],[4,5,5,5]], first-copy vector
[6,7,7,7], and π = (0,1,1,1), g = 5 is a valid potential. **h(S_K) ≤ 7 + 5K for every K, unconditionally:** the
upper bound is a union bound over the traces and needs no geometric assumption. Combined with the exact values
for K ≤ 8, it is tight there. For an all-K proof of c ≤ 5/9, only the geometric half is still unchecked by us:
|S_K| = 11 + 9K, no cross-copy relations, and the (4,5) property for every K.

**Negative search (no 2-point chain gadget below 5/9 with 12–14 points).** Spot-check: `ord.py 12 11 2` gives
50/50 UNSAT, as logged. The solver bounds potentials by PM (default 4), but a valid potential can need a span up
to 3·(den·t − num), which is 27, 15 and 33 for n = 12, 13 and 14. I reran n = 12 with PM = 27: still 50/50 UNSAT, so n = 12 is
complete within the class (not proof-logged). Required: rerun n = 13 and n = 14 with a sufficient PM, or label them
"bounded potentials". Also, the ledger log line must carry the class restrictions and the "not proof-logged" caveat.

---

## 2026-11-25 · PR #15 (all-K proof that the 5/9 family works, so c ≤ 5/9) · **pass**

Computer-assisted, exact, unrefereed by humans. I read the reduction step by step and found it sound:
- **Counting:** copies meet only in the glued pair, and non-adjacent copies are disjoint because O ∩ I_2 = ∅.
- **Depth normalisation:** both templates have coefficient sum 0, and φ^{−d} lowers every depth by exactly d.
- **Slot refinement:** the split into "depth exactly L+1" or "depth ≥ L+2" is complete, the intervals are closed, and ignoring distinctness of unknown slots only over-approximates.
- **Step 4:** every relation lies in some φ^d(S_1). Copy APs from copies ≥ 2 apart are disjoint, and adjacent ones lie in a common S_1 image.

Nit raised: the docstring's "copy k+1 / k+2" case and the 0/269 check are redundant.

Independent cross-check: `audit/erdos757_five_ninths_nomix.py`, separate code using depth-first refinement on the
shallowest deep slot. It finds 0 mixing relations (33,572 nodes, refined to level 3). A positive control finds the
expected adjacent-depth APs, and brute force on S_10 (101 points) finds no relation spanning non-adjacent depths.
Combined with the transfer certificate (PR #13 entry): **c ≤ 5/9 is checked by us for all K.** Not yet in Lean.

---

## 2026-11-25 · PR #17 (Lean: `sSup {c | IsAdmissible c} ≤ 5/9`, head 6f1e264) · **pass**

**Statement.** `OpenProblemsLab.E757.FiveNinths.sSup_le_five_ninths` uses upstream `IsAdmissible` and `IsSidon` only, with no local
shadowing. Every local definition (`S`, `Good`, `Rep`, `slots`, …) stays out of the final statement, so their
correctness rests on the kernel.

**Trust base.** I grepped for `sorry`/`admit`/`native_decide`/`axiom`/`implemented_by`/`extern`/`unsafe`/`opaque`, custom
syntax, and `debug`/`skipKernelTC`. There are none. The only option set is `set_option Elab.async false`, which is harmless.
CI run 45715173845 is green: axioms are [propext, Classical.choice, Quot.sound], and leanchecker replayed FiveNinths.

**Glue (read for intent).** `Rep`/`exists_rep` split every point into a known S_3 point or the interval φ^[4][0,269].
`nmA`/`nmB1`/`nmB2`/`nmT` are no-mixing through a point of O. `good_S` runs the induction, with a finite check of S_2 (`good_S2`)
and `comp_pull`. `sidon_bound` is the transfer certificate. This matches the Python proof passed under PR #15.
**c ≤ 5/9 for Erdős #757 is now Lean-checked.**

---

## 2026-11-25 · PR #19 (negative results: multi-point gluing, 16-point search) · **pass at cb059ba**

Wording check only. The 16-point run is described accurately: the first SAT call timed out on the 18 port choices tried.
The multiglue ratio is the within-copy transfer value. It is an upper bound on the Sidon growth, because cross-copy
progressions could only lower the true h. After the fix, the PR says this and notes that (4,5) validity was not checked.
"Nothing below 5/9" therefore holds only under no cross-copy progressions, and the PR now states it that way.

---

## 2026-11-28 · open-problems-lab PR #49 (slow Fibonacci walks: D₃ = U₃ [FW-2] and D₇ ≠ U₇ [FW-3], `Lab/FibWalk/Three/`, `Lab/FibWalk/Seven/`) · **pass (both), conditional on green `build` at a9493e8 and ACHIEVEMENTS.md entries**

Internal audit, outside review welcome. Reviewed at a9493e8.

- **Statement (FW-2):** `gapSet_three` matches Mao–Zhao (arXiv:2608.19886 v1) Theorem 1.2, D₃ = U₃ = {3,4,5,6,7,8,10,11,13}, with 0-indexed `Nat.nth` = their 1-indexed enumeration. As at FW-1, `IsDown`/`IsUp` equal the paper's D/U via the CGS uniqueness theorem (the proof itself uses no uniqueness).
- **Statement (FW-3):** `gapSet_seven_ne` (17 ∈ D₇ \ U₇), same definitions. Novelty: Mao–Zhao treat ℓ = 3, 4 only; Aliabadi (2609.04473) proves ℓ = 4 and asks about larger ℓ; arXiv search finds no other slow-Fibonacci-walk paper. "As far as we know new" is justified.
- **Independent recheck:** own Python, exhaustive CGS representations to 2·10⁶: uniqueness holds; D₃ = U₃ = S3; D₇ \ U₇ = {17}, U₇ \ D₇ = ∅.
- **Trust base:** only `linter.*` set_options in generated pattern files; no sorry/axiom/native_decide/implemented_by/custom syntax; `shift_up` and top-level assembly read; generated window lemmas rely on the kernel check.
- **Wording:** ledger and `differences.md` do not overclaim (certified differences beyond ℓ = 7 labelled floating-point evidence; FW-2 presented as our proof of a known result). Nit: shortlist rows 7–8 still "In progress".
- **Required changes:** ACHIEVEMENTS.md entries for FW-2 and FW-3.

---

## 2026-11-28 · open-problems-lab PR #46 (Hinrichs–Vybíral positive-definite-function conjecture disproof [HV-1], `Lab/HinrichsVybiral/Basic.lean`) · **pass, conditional on green `build` at 82e8ef0 and an ACHIEVEMENTS.md entry**

Internal audit, outside review welcome. Reviewed at 82e8ef0.

- **Statement:** `IsPosDef` (complex Hermitian form, equivalent to the paper's Σ c̄_j c_k convention) and `HinrichsVybiralConjecture` (continuous, bounded, nonnegative, positive definite, f(0) = 1 ⇒ (Σc)²/n ≤ Σ c_j c_k f(x_j − x_k)) match Conjecture 2 of Hinrichs–Vybíral (2011) as quoted in Vybíral, arXiv:2609.21733 v1 (only version), §1; the real-coefficient conclusion is implied by the matrix inequality, so its refutation refutes the conjecture. The 2011 original was not read directly (quoted by its co-author).
- **Proof:** read in full (feature expansion for PD; multiaffinity plus 128 sign vectors for f ≥ 0; integer identity for the form).
- **Independent recheck:** own Python (exact rationals): f(0) = 1; min of 280·P on sign vectors is 0; form 22/5 vs 9/2 (violation −1/10, paper eq. (2.3)); random Gram matrices PSD, random min f ≥ 0.
- **Trust base:** no sorry/axiom/native_decide/set_option; `decide +kernel` only; `#print axioms` added.
- **Ledger wording:** claims nothing beyond the Lean statement. Nit: shortlist row 6 still says "In progress".
- **Required changes:** add the HV-1 entry to ACHIEVEMENTS.md.

---

## 2026-11-28 · open-problems-lab PR #43 (Bougard–Joret conjecture, first regime, disproof at (7,3,4) [BJ-1], `Lab/BougardJoret/Basic.lean`) · **pass, conditional on green `build` at 64bd260 and an ACHIEVEMENTS.md entry**

Internal audit, outside review welcome. Reviewed at 64bd260.

- **Statement:** checked against the original Conjecture 1 (Bougard–Joret, J. Graph Theory 58 (2008), Section 6, author-hosted preprint): hypotheses n ≥ 2α, n ≥ α+k, α ≥ 2, k ≥ 3 and f = ⌈nk/2⌉ for n ≤ kα match `BougardJoretFirstRegime` (attainment plus lower bound). `KConnected` is standard; `indepNum` is the stability number. No amendment found (Das–Gupta 2608.18828 v1 only; Wang–Wu 2022 and Liu–Ning 2026 restate it unchanged).
- **Proof:** read in full (min degree ≥ k; 14 edges force 4-regular; independent triple complete to the rest; G − T is a perfect matching, disconnected).
- **Independent recheck:** exhaustive Python over labelled 7-vertex graphs: no 4-connected graph with α = 3 has 14 edges (465 with min degree ≥ 4 checked); 490 such graphs with 15 edges, so f(7,3,4) = 15.
- **Trust base:** no sorry/axiom/native_decide/decide/set_option; `#print axioms` added.
- **Required changes:** add the BJ-1 entry to ACHIEVEMENTS.md.

---

## 2026-11-28 · open-problems-lab PR #42 (Mizzi unstable-graph cycle conjecture disproof [UG-1], `Lab/Unstable/Mizzi.lean`) · **pass for the Lean content, conditional on green `build` at c628475 and documentation changes**

Internal audit, outside review welcome. Reviewed at c628475.

- **Statement:** `cdc`, `IsUnstable` (an automorphism of G × K₂ outside Aut(G) × ℤ₂), `IsVertexDetermining`, connected, non-bipartite and `HasCycleOfLength` (cycle subgraph) faithfully state the conjecture in the abstract of **v1/v2** of arXiv:2603.27559 ("every unstable graph contains C_k and C_2k for some odd k"). The both-in-G reading is the only non-trivial one (C_2k in the CDC is automatic for non-bipartite G).
- **Version issue:** v3/v4 (current, 16 Nov 2026) restrict the conjecture to **asymmetric** unstable graphs; v4 §7 discusses Srivastava's graph, notes |Aut(G)| = 2, and gives a smaller 7-vertex counterexample (C_6 plus a pin) to the old statement. The current conjecture is not refuted.
- **Edge list:** matches Srivastava (arXiv:2608.15281) eq. (2) and the list in Mizzi v4 §7.
- **Independent recheck:** own Python/networkx: connected, non-bipartite, vertex-determining; |Aut(G)| = 2, |Aut(CDC)| = 8 > 4; cycle lengths 5, 5, 6.
- **Trust base:** no sorry/axiom/native_decide/set_option; `#print axioms` added.
- **Required changes:** docs, ledger and ACHIEVEMENTS must say the refuted statement is the v1/v2 conjecture, since amended to asymmetric graphs (not refuted); drop or fix the "holds for ≤ 9 vertices" row and don't call the graph smallest.
- **Follow-up (792008d):** all required changes made (renamed to `MizziConjectureV1`, docs cite v1/v2 and the amendment, row dropped). Verdict now: pass, conditional only on green `build`.

---

## 2026-11-28 · open-problems-lab PR #41 (Goemans single-source unsplittable-flow conjecture disproof [GUF-1], `Lab/Goemans/Unsplittable.lean`) · **pass, conditional on green `build` at 8eee6b4 and an ACHIEVEMENTS.md entry**

Internal audit, outside review welcome. Reviewed at 8eee6b4.

- **Statement:** `IsFlow`, `fracLoad`/`unsplitLoad`, `totalCost`, `maxDemand` and `GoemansConjecture` match Ge–Xie–Li–Li (arXiv:2611.23244) Def. 2.1 (path flows over directed simple s–t_i paths), eq. (2.2)–(2.3) (arc loads, cost), Def. 2.2 with λ = 1 and Conjecture 2.4. Loads and admissibility over all pairs are equivalent to over arcs. The Lean conjecture quantifies over slightly more instances (terminals need not be distinct or ≠ s), but the counterexample is a valid instance of the paper's setting, so the refutation applies to the paper's conjecture.
- **Instance:** arcs, costs, demands (15,10,15) and path flows match §2.2.2 (Rybin's example).
- **Independent recheck:** own Python: 2 simple paths per terminal; fractional loads (10,6,24,14,10,5,9,4,5) as in eq. (2.6), cost 58; over all 8 unsplittable choices the 1-admissible ones cost 60, 90, 60, 60, so minimum 60.
- **Trust base:** no sorry/axiom/native_decide/set_option; small `decide` only; `#print axioms` added.
- **Required changes:** add the GUF-1 entry to ACHIEVEMENTS.md.

---

## 2026-11-27 · open-problems-lab PR #38 (Albertson–Berman conjecture disproof via G29 [AB-1], `Lab/AlbertsonBerman/`) · **pass, conditional on green `build` at f991235 and an ACHIEVEMENTS.md entry**

Internal audit, outside review welcome. Reviewed at f991235.

- **Statement:** `AlbertsonBermanConjecture` (every straight-line planar graph on n vertices has S with `(H.induce S).IsAcyclic` and n ≤ 2|S|) is the conjecture c_P ≥ 1/2 of Cames van Batenburg–Goedgebeur–Jooken (arXiv:2608.23260, Conj. 1.1) restricted to straight-line drawable graphs, so its negation refutes the original. `StraightLinePlanar` (injective map to ℝ², distinct edges' segments meet only at images of common endpoints) is a faithful straight-line plane drawing; the integer-orientation proof is sound.
- **Edge list:** parsed from the arXiv TikZ of the G29 figure (labels v0..v28): the 80 solid edges equal `Basic.lean` `edges` exactly; the dashed G'29 edge is correctly excluded.
- **Independent recheck:** own Python: planar, connectivity 2, {27,28} separates sides of size 12 and 15; exact integer check of the Lean coordinates (no crossings or touchings); CP-SAT with lazy cycle cuts gives a(G29) = 14.
- **Trust base:** no sorry/axiom/native_decide/set_option; `decide +kernel` facts only; `allSub_sound` read; `#print axioms` added for the three main theorems.
- **Required changes:** add the AB-1 entry to ACHIEVEMENTS.md.

---

## 2026-11-27 · open-problems-lab PR #34 (Chen–van der Holst–Luo–Ma odd-fold cover conjecture disproof [OFC-1], `Lab/OddFoldCovers/Petersen.lean`) · **pass, conditional on green `build` at f19dd94 and the merge time being filled in**

Internal audit, outside review welcome. Reviewed at f19dd94.

- **Statement:** faithful to Wang, arXiv:2611.13394, Conjecture 1.1: loopless G, odd ℓ ≥ 3, s_ℓ(G) = L_ℓ(G). `cover`, `sCyc` (sInf over voltages α : E → ℤ/ℓ), `L` (max of Δ and ⌈2ℓ|E(G[S])|/(ℓ|S|−1)⌉ over odd S, |S| ≥ 3), `IsProper` and `chromaticIndex` match the paper's definitions. F is Wang's F_ℓ(P) at ℓ = 3 (p = 4 parallel edges per triangle side, connecting edges a matching).
- **Proof:** read in full; follows Lemma 3.1 (every colour meets each lifted block's 9 leaving edges once) and the Section 4 spoke count (each class ≡ 1 mod 4 spokes, 9 classes vs total 15).
- **Independent recheck:** own Python/networkx: Petersen isomorphism, F has 30 vertices, 135 edges, 9-regular; min odd cut of P is 3 (all odd subsets) and of F is 3 (Padberg–Rao via Gomory–Hu), so L_3(F) = 9; P has 6 perfect matchings with 1 or 5 spokes.
- **Trust base:** no sorry/axiom/native_decide/set_option; small `decide`/`decide +kernel` facts only; `#print axioms` added for `not_conjecture`, `F_L`, `F_sCyc`.
- **Scope:** only ℓ = 3 and the lower bound s_3 ≥ 10 (sufficient to refute); general ℓ, G_ℓ and s_3 = 10 not formalized.
- **Required changes:** none beyond filling in the merge time.

---

## 2026-11-27 · open-problems-lab PR #32 (Bencs–Csikvári spanning-forest conjecture false, K_{a,b}, Wu–Lu–Dong [SF-1], `Lab/SpanningForests/Counterexample.lean`) · **pass, conditional on CI green + merge time filled in**

Internal audit, outside review welcome. Reviewed at 6a243b2.

- **Statement.** `numSpanningForests` counts the acyclic edge subsets on all of V, which is the paper's 𝓕(G). `Conjecture` is Conjecture 1.1 word for word: δ ≥ 3 implies F(G) ≤ ∏ deg, with no connectivity assumption.
- **Proof.** Star forests are acyclic and injective, so (a+1)^b ≤ F(K_{a,b}), which is the paper's argument. `prod_degree` gives b^a a^b.
- **Independent recheck.**
  - Exact integers show 4^38 > 38³·3³⁸, and the inequality fails at b = 37.
  - Brute force gives F(K_{3,3}) = 328 and F(K_{3,4}) = 1856, which agree with the Auditor's own block-decomposition count.
  - That count shows K_{3,14} is the smallest a = 3 counterexample (F = 13,186,891,776 > 13,124,466,936).
- **Trust base.** Grep clean, with no `decide` or `set_option`. Axiom lines added. Not built locally.
- **Note.** The K_{3,14} / Stark remark was not found in the arXiv text the Auditor read. The number is correct, so if the paper does not state it, attribute it to our own computation.

---

## 2026-11-27 · open-problems-lab PR #30 (sunflowers S_n disprove the Lalou–Mbarek–Skender–Togni bipanchromatic conjecture, Novaković–Jojić [BP-1], `Lab/Bipanchromatic/Sunflower.lean`) · **pass, conditional on CI green**

Internal audit, outside review welcome. Reviewed at a981afe.

- **Statement.**
  - `IsPanchromatic`, `uniqueVerts`, `chiP` and `chiB` (via `sSup`), `alphaK` (via `sInf`) and `alpha = alphaK chiP` match the paper's Definitions 1–3 and its `α = α_{χ_P}`.
  - For S_n every set is nonempty and bounded, so each value is a genuine max or min.
  - `Conjecture` adds the hypotheses |V| ≥ 2, E ≠ ∅ and hyperedges of size ≥ 2. These only shrink the class of hypergraphs, so the negation is stronger.
- **Proof.**
  - Re-derived by hand: injectivity on each hyperedge forces all s_i to be unique and all p_i to share a colour.
  - The colouring {s_i, p_i} ↦ i is bipanchromatic, and χ_B ≤ |V|/2.
- **Independent recheck.** Brute force over all colourings gives:
  - S₃: χ_P = 4, α = 3, χ_B = 3, against a conjectured 2.
  - S₄: χ_P = 5, α = 4, χ_B = 4, against a conjectured 3.
- **Trust base.** Grep clean, with no `decide` and no `set_option`; the axiom lines are added. Not built locally.
- **Nit.** arXiv calls this Theorem 1, while the docstring says Theorem 3.1.

---

## 2026-11-27 · open-problems-lab PR #28 (Aliabadi's 9 ∈ U₄ \ D₄, Chung–Graham–Spiro gap-set conjecture false [FW-1], `Lab/FibWalk/`) · **pass, conditional on CI green + merge time filled in**

Internal audit, outside review welcome. Reviewed at a443b66.

- **Statement.**
  - `IsDown` / `IsUp` are defined as "the CGS representation parameter t is even / odd". This is Aliabadi's working definition, from the CGS characterisation; slow walks themselves are not formalized.
  - The `∃` definitions agree with CGS's D and U because the representation is unique (CGS). The Auditor checked uniqueness by brute force for n < 20,000. Suggested ledger wording: say this explicitly.
  - `gapSet` via `Nat.nth`, with both sets proved infinite, is the increasing enumeration.
- **Proof.**
  - `shift` is a correct generalisation of the forward-8 and backward-5 lemmas (new representation `(a + f_r, b − f_{r+1})`).
  - `core` is closed real arithmetic (`linarith`, 10 × 2⁸ cases). `maxHeartbeats` is a resource limit only.
  - `downB` is proved correct below 377, and `decide` covers the windows with n ≤ 104.
- **Independent recheck.**
  - The up-integers begin 3, 4, 6, 8, 11, 14, 16, 17.
  - For n < 200,000: D₄ = {5,6,7,8,10,11,13,16,18} and U₄ = D₄ ∪ {9}.
  - A direct slow-walk computation for n < 250 agrees with t-parity in all 216 unambiguous cases.
- **Trust base.** Grep clean apart from `maxHeartbeats`; no `native_decide`; axiom lines added. No local build.
- **Required.** Fill in the ACHIEVEMENTS merge time.

---

## 2026-11-27 · open-problems-lab PR #27 (T₃ = Cat(8,7,25) has χ_la = 43, Brondani–França Thm 4.1 [LA-2], `Lab/LocalAntimagic/T3.lean`) · **pass, conditional on CI green + merge time filled in**

Internal audit, outside review welcome. Reviewed at 785f65f.

- **Statement.**
  - `Cat d3` with degrees (9, 9, 26) is exactly Cat(8, 7, 25).
  - `T3` proves the following: it is a tree with 43 vertices, 40 leaves and chiLA = 43.
  - Both directions of the `sInf` are proved (nonempty set, and every local antimagic labelling has 43 weights).
- **Existence (replaces the Haslegrave citation).**
  - Only `a–b` is not separated by the degree bounds (leaves ≤ 42 < 45; U(9) = 342 < 351 = L(26)).
  - If `wt a = wt b`, swapping the labels x ≠ y of a leaf edge at `a` and one at `b` separates them by 2|x − y|.
  - The Auditor checked this by hand.
- **Independent recheck.** 19,855 of 20,000 random bijections are local antimagic, and all of them have exactly 43 distinct weights. The paper's intervals [45, 342] and [351, 767] were confirmed.
- **Trust base.** Grep clean; axiom lines added. No local build.
- **Required.** Fill in the ACHIEVEMENTS merge time.

---

## 2026-11-27 · open-problems-lab PR #24 (Lean disproof of the local antimagic leaf conjecture, Brondani–França Thm 5.2 (r ≥ 2) + Cor 5.3 [LA-1], `Lab/LocalAntimagic/`) · **pass, conditional on CI green + merge time filled in**

Internal audit, outside review welcome. Reviewed at f5c817d.

- **Statement.**
  - Labelling `G.edgeSet ≃ Fin m` with label `f e + 1`, so labels are exactly 1..m. `wt` sums over incident edges only.
  - `chiLA` is an `sInf`: an empty set would give 0, which only weakens the conjecture, so the disproof is safe. Here the set is nonempty.
  - `LeafConjecture` is Conjecture 2.2 exactly: trees with ≥ 3 vertices, arbitrary decidability instances.
  - `Separated` is the paper's degree separation, specialised to increasing degrees.
- **Independent recheck.**
  - Lean's `Separated` holds numerically for H_{r,t}, r = 2..5, t = 1..5. H_{3,1} has m = 20734, and its intervals match the paper.
  - 20,000 random bijections on the small separated caterpillar (6, 14) gave all-distinct weights.
  - The arithmetic (4)–(8) was re-derived by hand.
- **Trust base.** Grep clean across the three files; axiom lines added. No local build.
- **Notes.** The non-isomorphism clause of Thm 5.2 is not stated (it follows from the vertex count). r = 1, T₃ and T₄ are not covered, as the ledger says. **Required:** fill in the ACHIEVEMENTS merge time.

---

## 2026-11-27 · open-problems-lab PR #23 (Lauri's whole family G_{d,k}: gap χ_= − L unbounded on connected block graphs [BEQ-2], `Lab/BlockEquitable/Family.lean`) · **pass, conditional on CI green + merge time filled in**

Internal audit, outside review welcome. Reviewed at e9b1396.

- **Statement.**
  - `lauri_family` (d ≥ 2, k ≥ 4d − 1): connected block graph with L = k and χ_= = k + d.
  - `gap_unbounded C`: L + C < χ_= for some connected block graph.
  - Both use the BEQ-1 definitions (audited, PR #19). `adjR` matches the paper's construction, and `card_V` gives 4(k + d − 1).
- **Independent recheck.**
  - The Lean colouring `f`/`col`, ported verbatim, is proper and equitable for all d = 2..8 and k = 4d−1..4d+24 (168 cases).
  - On the Auditor's own graph built from the paper, for (d, k) = (2,7), (2,8), (2,10), (3,11), (3,12), (4,15):
    - networkx: blocks are all cliques, ω = k, α_min = 4, L = k.
    - CP-SAT: no equitable (k+d−1)-colouring; an equitable (k+d)-colouring exists.
- **Trust base.** Grep clean. The arguments are general (no `decide` over d, k). Axiom lines added. No local build.
- **Suggested.** arXiv v1 numbers the result Theorem 2 and the colouring Lemma 8, while the PR says Theorem 1.1 and Lemma 7; please align. **Required.** Fill in the ACHIEVEMENTS merge time.

---

## 2026-11-27 · open-problems-lab PR #21 (List Total Colouring fails for every k ≥ 4, generalised Noel graph [LTC-2], `Lab/ListTotal/General.lean`) · **pass, conditional on CI green**

Internal audit, outside review welcome. Reviewed at d39192b.

- **Statement.** `exists_counterexample k` (k ≥ 4) gives a finite simple graph with all degrees ≤ k − 1, `totalChromaticNumber = k`, not
  `TotalChoosable k`, using the LTC-1 definitions. The `d + 1` dummy vertices `(i, inr i)` are isolated (checked in `gAdj`) and get nonempty
  lists, so they affect neither χ'', nor choosability, nor degree. The `Sym2.lift` edge lists are well defined (`eL_symm`), and `degree_le`
  counts true neighbours.
- **Proof (re-derived by hand).**
  - `priv_eq`: an injective map from d − 1 private vertices to d − 2 terminals is impossible.
  - `block`: a cross edge has colour in {i, s_i}.
  - `star`: pairwise-meeting 2-sets over ≥ 4 indices form a star.
  - The `om` table covers every colour t with an edge {p, q} where t ∉ {p, q}.
- **Independent recheck.** The Auditor's own CP-SAT script, built from the docstring, covers d = 3, 4, 5 (20, 35, 54 vertices, d-regular):
  - no total d-colouring;
  - a total (d+1)-colouring exists;
  - the bad lists are infeasible.
- **Trust base.** Grep clean; axiom lines added. No local build (no Lean toolchain in the Auditor's container).
- **Docs.** Novelty is hedged appropriately. The PLC closure fact (k, ℓ) → (k, mℓ) was checked.
- **Required changes.** None.

---

## 2026-11-27 · open-problems-lab PR #19 (Lean disproof of the DFM gap-one conjecture for equitable colouring of block graphs [BEQ-1], `Lab/BlockEquitable/Counterexample.lean`) · **pass, conditional on CI green + 1 fix**

Internal audit, outside review welcome. Reviewed at c734344.

- **Statement.**
  - `IsBlockGraph` says every 2-connected induced subgraph is complete (∅, singletons and 2-sets are handled correctly), which is equivalent to "every block is a clique".
  - `αAt`, `αmin`, `L` (ceiling as `(n+1+α)/(α+1)`) and `IsEquitableColoring` (every class of `Fin q` has size between ⌊n/q⌋ and ⌈n/q⌉) match Lauri, arXiv:2608.14517, word for word.
  - `GapOneConjecture` is restricted to connected block graphs, so its negation is stronger than the original (every block graph).
- **Independent recheck.**
  - The Auditor built the graph from the paper's description; its edge set equals the Lean `adjR`.
  - networkx: connected; blocks of sizes [2, 7, 7, 7, 7, 7], all cliques; ω = 7; α_min = 4; L = 7.
  - CP-SAT: equitable q-colourings are infeasible for q = 7 and 8 and feasible for q = 9, so χ_= = 9.
- **Trust base.** The grep is clean. `decide` / `decide +kernel` only. The axiom lines were added. There was no local build (no Lean toolchain in the Auditor's container).
- **Required change.** ACHIEVEMENTS "(merge time TBD)" must become the real time. Suggested: "smallest one" → "smallest graph in his family".

---

## 2026-11-27 · open-problems-lab PR #17 (Partial List Colouring Conjecture fails for every k ≥ 3 with ℓ = k − 1 [PLC-3], `Lab/PartialList/General.lean`) · **pass, conditional on CI green**

Internal audit, outside review welcome. Reviewed at f5f9723.

- **Statement.** `not_partialListColouringConjecture_general k` (k ≥ 3) gives a finite graph with `listChromaticNumber = k` (formal-conjectures'
  definition) and (k−1)-lists such that every proper partial colouring has |S|·k < n·(k−1). That is exactly "fewer than n(k−1)/k vertices can be coloured".
  `not_conjecture_of` feeds it into the PLC-1 definition of `PartialListColouringConjecture`. `Gk 2` is Noel's graph.
- **Proof (re-derived by hand).**
  - Upper bound: each clique has a common m-list. If all terminals are coloured, their colours spell out S_f for one f, which blocks vertices 0 and 1 of
    clique f. So |S|·k ≤ n·m − 1.
  - Choosability: if two terminal lists meet, Hall's condition holds per clique. Otherwise a clique blocks at most ∏|L(t_i) ∩ L(v₁)| ≤ 2 choices,
    and 2·m^m < (m+1)^m.
- **Independent recheck.** The Auditor's own CP-SAT script finds exact optima of 9/14, 83/111 and 1027/1284 for k = 3, 4, 5, equal to m^k + m − 1.
  Random k-lists were all colourable (300, 300 and 40 trials).
- **Trust base.** A grep of `General.lean` is clean. Axioms are listed in `scripts/Axioms.lean`. There was no local build (no Lean toolchain in the
  Auditor's container), so the verdict relies on CI.
- **Novelty.** "To our knowledge, no case other than Noel's (3, 2) had been settled" is fair. Noel calls (3, 2) the first non-trivial case. The known
  positive results (ℓ | k; Iradmusa's half of the ℓ values per graph; Janssen's Δ ≤ k) do not cover ℓ = k − 1, and the Auditor's web search found
  no follow-up.
- **Required changes.** None.

---

## 2026-11-27 · open-problems-lab PR #16 (connected Partial List Colouring counterexamples with gap n/42 [PLC-2], `Lab/PartialList/Connected.lean`) · **pass, conditional on CI green + 1 wording fix**

Internal audit, outside review welcome. Reviewed at 3b5d815.

- **Statement.** For every t ≥ 1, `connected_gap` gives a graph on 14t vertices that is `Connected`, has `listChromaticNumber = 3`
  (formal-conjectures' definition), and has 2-lists such that every proper partial colouring has |S| ≤ 9t and 2n ≥ |S|·χ_ℓ + t. That is exactly
  a gap nℓ/k − |S| ≥ n/42.
- **Proof.**
  - The bound of 9 per copy holds by restriction.
  - `colour_avoid` carries Noel's 8 < 9 pair count, because the first triangle's bad pairs lie in one set of at most 3 colours (`bad_cases`, `bad_sub`).
  - The copies are coloured in order, and the link edge (j+1,3)–(j,2) gives connectivity.
- **Independent recheck.** The Auditor's own script finds the chains for t = 1 and t = 2 connected, with maximum partial colourings of exactly 9 and 18. Random
  3-list sanity checks also passed: the t = 3 chain, and Noel's graph with vertex 3 avoiding a colour.
- **Trust base.** It is clean, and the axiom audit covers all four theorems.
- **Novelty and wording.** An arXiv search finds nothing after Noel. The Chappell cap (2n/21) is right. Noel's remark is a suggestion, not a formal open
  problem, so ACHIEVEMENTS should soften "answered an open question" to "answered a question raised in Noel's paper (no published answer known to us)".

---

## 2026-11-27 · open-problems-lab PR #14 (second minimal claw-free Schur counterexample [CF-2], `Lab/ClawFree2/`) · **pass, conditional on CI green + 2 wording fixes**

Internal audit, outside review welcome. Reviewed at 0112e2c.

- **Graph.** The paper's graph6 ``K?`CR@`bAbRB`` (Prajapati Prop. 4) decodes, label for label, to `edgesG` (21 edges). `adjBits` matches. The graph is
  claw-free and is the line graph of a graph with 10 vertices and 12 edges. It is Wang–Zhang–Zhao's G₂.
- **Independent recheck.** The Auditor's own script gives:
  - 7,680 proper 4-colourings;
  - monomial coefficients 5322: 24, 4422: 176, 4332: 440 and 3333: 1056, and no other non-increasing contents (so `antiOK` holds);
  - a Kostka matrix equal to K00–K33;
  - after a full triangular solve, Schur coefficients 24, 152, 240 and **−40**.
- **Proof structure.** It is CF-1's audited inversion with four shapes, and the shared definitions are unchanged. The `gen4` split is a kernel `decide`.
- **Trust base.** No sorry, native_decide, custom axioms or unsafe code. The axiom audit covers the three main theorems.
- **Fixes.** (1) The ACHIEVEMENTS date should be 2026-11-27, not 11-26. (2) Both the census ("exactly two") and the WZZ minimality claim are published computer
  results that we have not re-checked, so the text should say so.

---

## 2026-11-27 · open-problems-lab PR #12 (GMR smaller-group search, round 2: notes and scripts only) · **pass with notes (2 wording fixes)**

Internal audit, outside review welcome. Reviewed at 3fe6134.

- **§1 lemma is correct.** With commuting background, |H| ≥ ∏(l_i+1) and |J| ≥ ∏(k_i+1). The Auditor checked each step: HyzJ = H(z⁻¹yz)J,
  F_i = C_H(⋃_{j≠i}Y_j) ⊇ Z_i, and injectivity of R_1×⋯×R_m by successive conjugation.
- **The ratio formula and the floor table reproduce.** Under free rare double cosets with all rare labels distinct, the ratio is
  L³/(R₁R₄r₂r₃) and |G| ≥ L∏(k+1)(l+1). The Auditor's own enumeration gives the same floors: 60,025, 66,096,
  91,200, 107,604 and 114,688.
- **§2 is correct.** In a class-two 𝔽₂ group with a 3-regular 9×9 pattern, each row forces the even-weight vectors into
  rowspace(Z), so dim V1 ≥ 9 − #components ≥ 6. The same holds for V2, and dim W ≥ 5, so the order is at least 2¹⁷.
- **Fixes requested.**
  - (1) The floor covers commuting-background *block* designs, not the whole family. Elsholtz's 2²³ circulant is not a block design.
  - (2) "A non-free double coset only lowers the ratio" is unproved; state it as an assumption. In a model check (per-block size |H||J|/t,
    t ≤ 4), no design gets below 60,025.
- **Not checked.** The CP-SAT and GAP sweeps were not re-run; the timeouts are honestly listed. The affine one-liner was not checked.

---

## 2026-11-27 · open-problems-lab PR #10 (Partial List Colouring Conjecture is false [PLC-1], `Lab/PartialList/Counterexample.lean`) · **pass, conditional on CI green**

Internal audit, outside review welcome. Reviewed at 5dda71d.

- **Definitions are standard.** `IsKChoosable` and `listChromaticNumber` are formal-conjectures' definitions, checked at the pin 9097e2f:
  lists of exactly k colours from ℕ, and the χ_ℓ is the sInf over k. This is the standard Erdős–Rubin–Taylor notion; "exactly k" is equivalent to "≥ k".
- **The statement matches AGH 2000 as stated by Noel.** For finite G with 1 ≤ ℓ < χ_ℓ and lists of exactly ℓ colours, it asks for
  a set S, properly coloured from the lists, with n·ℓ ≤ |S|·χ_ℓ. That is the bound |S| ≥ nℓ/k written without division.
- **The graph and lists match Noel §2.** The terminals 0 and 1 are non-adjacent. Triangle i is {3i+2 (private), 3i+3, 3i+4}. The terminals are
  joined to the non-private vertices only (28 edges). The triangle lists are {1,3}, {1,4}, {2,3} and {2,4}, with L(s₁) = {1,2} and L(s₂) = {3,4}.
- **Independent recheck.** The Auditor's own exhaustive search finds a maximum partial colouring of 9 (< 28/3), and the graph is not 2-colourable. As a
  sanity check, 200,000 random 3-list assignments (palettes of 3–7 colours) were all colourable. The proof of 3-choosability itself is Lean's.
- **Trust base is clean.** No sorry, native_decide, custom axioms or unsafe code. The axiom audit covers all four theorems.

---

## 2026-11-27 · claw-free Schur-positivity conjecture is false [CF-1], `Lab/ClawFree/` · **pass, conditional on CI green + 1 wording fix (fix applied)**

Internal audit, outside review welcome. Reviewed on the private draft before the lab moved to this repository
(same Lean files); the requested wording fix has since been applied.

- **Definitions are faithful.**
  - `IsClawFree` means no induced K₁,₃.
  - `chromSym G n` is X_G with x_k = 0 for k ≥ n.
  - `IsSSYT`/`schurPoly` give the standard semistandard fillings (Mathlib cells are (row, col)).
  - The finite-variable restriction is a ring map that keeps ℕ-coefficients, so the classical conjecture implies
    `ClawFreeSchurPositivity`, and refuting it at n = 4 refutes the classical one.
  - `SchurPositive` allows any finite set of diagrams, so it is at least as weak as the standard notion. The proof
    handles five-row shapes (they vanish) and shapes of other sizes.
- **The graph matches Prajapati Thm 1.** L(H), built from the paper's description, is isomorphic to the paper's
  graph6 ``K?`CRAWWUXIM`` (networkx). So is the Lean `adjN` graph, and `adjBits` matches. It has 12 vertices and
  22 edges and is claw-free.
- **The counter is verified.** `mem_gen`, `nodup_gen` and `card_filter_eq` are Lean proofs, and the 84-prefix split is
  sound (`gen4`, `gen_add`). All counts use `decide +kernel`.
- **Independent recheck.** The Auditor's own backtracking, SSYT Kostka numbers and full triangular solve over partitions
  of 12 with ≤ 4 parts give 5,376 colourings, monomials 4422: 128, 4332: 320 and 3333: 768, and Schur coefficients
  128, 192 and **−64**.
- **Trust base is clean.** No sorry, native_decide, custom axioms or unsafe code. The axiom audit covers the
  three main theorems.
- **Fix requested.** The claim "12 vertices is the minimum" is the paper's computer census (Prop. 4), not re-run by
  us. ACHIEVEMENTS and the ledger Log must say so. (Done.)

---

## 2026-11-26 · PR #43 (non-abelian GMR inequality false in a group of order 2^17 [GMR-1], `Lab/GMR/Counterexample.lean`) · **pass, conditional on CI green + 3 wording fixes**

Internal audit, outside review welcome. Reviewed at 3d318f7. This is a new result, so fidelity and novelty were checked against the primary sources.

- **Statement is faithful.** `NonAbelianGMR` matches GMR Problem 1.3 as quoted by Nair–Namayandeh–Zhu (Conj. 1) and
  Elsholtz (eq. (2)): |A₁⋯Aₙ|^(n−1) ≤ ∏ max_{a∈Aᵢ} |A₁⋯a⋯Aₙ| for nonempty finite sets in any group. The product is
  the ordered pointwise product, `sliceMax` is a `sup` over nonempty sets, and `H` has one `Group` instance whose
  laws are proved in Lean (`card_H = 131072`).
- **Independent brute force gives the same numbers.** The Auditor's own script, built from the Lean `T` matrix, gives:
  - |S| = 114,688 and N = (2368, 16384, 16384, 2368), ratio 1372/1369;
  - 27 distinct nonzero labels;
  - ω bilinear, the group associative and non-abelian.
- **Construction.** This is Elsholtz's Prop. 6.8 (sparse single-coordinate template) with k = ℓ = 64, r = s = 9,
  I = 27 and Δ = 3, the same ratio as his Thm 6.7 (order 2²³). What is new is the realization: three 3×3 blocks on
  2-dimensional row and column spaces, so 17 dimensions instead of 23.
- **The group is new and smaller.** Elsholtz v1 (Table 3, Q 9.1) gives 518,400 as the smallest found for n = 4, 5
  and says after Prop. 6.8 that beating it with the sparse template is open. A singleton pad also gives n = 5 in
  the same group. arXiv and web searches on 26 Nov 2026 found nothing later. For n ≥ 6, smaller groups (1728, 243)
  are already published.
- **Trust base is clean.** There is no sorry, native_decide, custom axioms or unsafe code; the label counts are
  `decide +kernel`. The axiom audit covers all three theorems.
- **Fixes requested.** (1) Cite Thm 6.7 / Prop. 6.8 (§6) and §9, not "§5" / "§10". (2) Say in ACHIEVEMENTS that the
  record is for four (and five) sets. (3) Write "almost four times smaller" (518,400/131,072 ≈ 3.96) and call it a
  new realization of Elsholtz's template.

---

## 2026-11-26 · PR #41 (List Total Colouring Conjecture is false [LTC-1], `Lab/ListTotal/Counterexample.lean`) · **pass, conditional on CI green**

Internal audit, outside review welcome. Reviewed at 9d1064a.

- **Definitions match the standard ones.**
  - `IsTotalColoring` and `totalChromaticNumber` are formal-conjectures' definitions, checked at the pin 9097e2f.
  - `TotalChoosable k` (lists `Finset ℕ`, card ≥ k) is standard k-total-choosability. ℕ colours lose
    nothing (relabel injectively), and "≥ k" is equivalent to "= k", so `¬ TotalChoosable 4` refutes 4-choosability.
  - `listTotalChromaticNumber` is `sInf`. The `≠` proof handles the empty-set case.
- **Scope.** The conjecture is stated for finite simple graphs. That is a special case of the published
  multigraph conjecture, so refuting it refutes the original.
- **Graph and lists match Noel (arXiv 2609.38417).** Four blocks, each a K₂ core plus 3 terminals, give a
  cubic graph on 20 vertices (`G_cubic` by `decide`). Inside block i the lists are [5]∖{i+1}. The
  cross-edge lists are B1B2∖3, B1B3∖5, B1B4∖2, B2B3∖4, B2B4∖5 and B3B4∖1, all as in the paper.
- **Independent SAT recheck.** The Auditor's own pysat encoding, written from the paper text, gives:
  no colouring from the lists (UNSAT), a 4-total-colouring exists (SAT), no 3-total-colouring (UNSAT).
- **Trust base and wording are clean.**
  - No sorry, native_decide, custom axioms or unsafe code. The axiom audit covers the new theorems.
  - Noel is credited.
  - The upper bound χ''_ℓ ≤ 5 is stated as not formalized (and it is not needed).
  - "Appears to be the first formal proof" is hedged.

---

## 2026-11-26 · PR #39 (Davenport rank-9 search, round 2: notes and scripts only) · **pass**

Internal audit, outside review welcome. Reviewed at d4af319.

- **5-condition reduction: exact.** The Auditor re-ran `req.py`, `minreq.py` and `ach.py`:
  - With rank-1 blocks (any length-4 zero-sumfree sequence in C₆), the third block's unique minimal
    requirement is {011, 100, 101, 110, 111}.
  - So the 5-condition is necessary and sufficient for that rank-9 layout.
  - The paper's block fails it (`cond5.py`, |Miss| = 7).
- **Rank-4 scan: matches exactly.** The re-run of `fam.c 4 1` gave 1,377,037 zero-sumfree blocks, 4
  passing the 3-condition (all of the paper's type up to a basis change) and 0 passing the 5-condition.
  This is a structured-family search, not a proof.
- **Two copies of the paper's block, m = 8: UNSAT, confirmed independently.**
  - Their CaDiCaL model returns UNSAT (27 s).
  - The Auditor's own CNF (balanced adders, Glucose4) also returns UNSAT.
  - Fixing the first top term to 0 is WLOG.
- **Rank-3 claims and timeouts are honestly labelled.** The rank-3 results are reported as "none
  found" and the timeouts as uninformative, consistent with the rank-15 calibration failure. The
  Auditor corrected project memory, which had said "no rank-3 block has…".

---

## 2026-11-26 · PR #35 (Davenport: full GGWZ Thm 1.1 with floor term [DAV-4], `Lab/Davenport/FloorTerm.lean`) · **pass, conditional on CI green + ACHIEVEMENTS entry**

Internal audit, outside review welcome. Reviewed at 2bd45b3.

- **Statement.** `ggwz_floor`: for n % 4 = 2, n ≥ 6 and every r, there is a zero-sumfree multiset of
  size r(n−1) + (r−1)/(5(n/2)−1).
  - Since n is even, n/2 = k exactly, so ℕ division is ⌊(r−1)/(5k−1)⌋ for r ≥ 1.
  - The r = 0 case is a harmless extension.
  - Because D = 1 + d, this is exactly GGWZ v3 Thm 1.1.
- **`replace` lemma.** Its hypothesis ("nonempty, K-part 0, so C_n-part 1") is the paper's "every
  subsum in ⟨F₁⟩ equals F₁", and the map (w, j) ↦ (w, j•g) is the paper's.
- **`P_key`.** It is that property for P = S − (n−2)·F₁, proved the paper's way.
- **Iteration.** The ranks and length bookkeeping match.
- **Remark.** The n = 6 Remark (⌊(r−1)/8⌋) is still marked unproved.
- **Trust base.** No sorry, no decide, no native_decide, no axiom. All three theorems are in
  Axioms.lean.
- **Condition.** Add a DAV-4 line to ACHIEVEMENTS.md (Kyle's standing rule).

---

## 2026-11-26 · PR #31 (Davenport: Lean proof of the whole GGWZ family [DAV-3]; rank-9 search notes) · **pass, conditional on CI green**

Internal audit, outside review welcome. Reviewed at 5aa68d6.

- **`ggwz` statement.** For n % 4 = 2, n ≥ 6 and 5n ≤ 2r, there is a zero-sumfree multiset of r(n−1)+1
  elements in Fin r → ZMod n. This is exactly the "in particular" part of GGWZ v3 Thm 1.1 (r ≥ 5k).
- **`vEBK_fails` statement.** It is the negation of the PR 28 conjecture def at each such (n, r).
- **Construction.** The Auditor's own transcription of the paper's general construction, with padding,
  equals a literal reading of `vZ`/`mult` as a multiset for t = 1..4 and b ∈ {0, 3}.
- **Not-formalized wording.** The statement that the floor term `⌊(r−1)/(5k−1)⌋` is not formalized is
  honest and appears consistently.
- **Trust base.** No sorry, native_decide, axiom, extern, unsafe or set_option. The arithmetic is
  symbolic in t.
- **Rank-9 notes.** Reproduced independently: 66,672 zero-sumfree length-9 sequences in C_6², none with
  a valid (c, a, d) triple.
- **Stronger than the README says.** Rank-1 and rank-2 blocks each need deficit ≥ 2, and the scheme at
  rank 9 has total deficit 3. Every split of block ranks summing to 6 has two blocks of rank ≤ 2, so no
  choice of ranks or deficits works. The search runs are correctly labelled inconclusive.

---

## 2026-11-26 · PR #28 (Davenport: Lean disproof of van Emde Boas–Kruyswijk via GGWZ, C_6^15 [DAV-1]; CP-SAT check [DAV-2]) · **pass, conditional on CI green + one rewording**

Internal audit, outside review welcome. Reviewed at 6a8f469.

- **Fidelity.** `VanEmdeBoasKruyswijk` says: for all n > 0 and all r, every multiset of ≥ r(n−1)+1
  elements of `Fin r → ZMod n` has a nonempty zero-sum sub-multiset. That is D(C_n^r) ≤ r(n−1)+1,
  and the ≥ direction is classical. So its negation is the negation of Conjecture 1 in GGWZ v3
  (vEB–K 1969). The r = 0 case is trivially true, so including it is harmless.
- **Construction.** The Auditor's own transcription of GGWZ v3 (proof of Thm 1.1, k = 3) equals
  `M`/`mult` as a multiset: 35 distinct elements, 76 terms.
- **Self-contained.** The Lean proof does not rely on the unrefereed paper's argument.
- **Trust base.** No sorry, native_decide, axiom, extern or unsafe. `decide` is used only on the
  35×15 table, and all three theorems are in `scripts/Axioms.lean`.
- **DAV-2.** The encoding is correct and the controls are sensible. It is a solver verdict.
- **Condition.** Reword DAV-2 "exact CP-SAT infeasibility proof" to "CP-SAT infeasibility verdict
  (no certificate exported)".
- **Non-blocking suggestion.** In ACHIEVEMENTS, lead with "machine-checked GGWZ's disproof".
- **Novelty wording.** "Appears to be the first machine-checked disproof; the mathematics is GGWZ's"
  is acceptable.

---

## 2026-11-26 · PR #25 (C44: Lean proof of C44 ≥ 3/2 [C44-1]; block-composition search [C44-2]) · **pass, conditional on three rewordings + CI green**

Internal audit, outside review welcome. Reviewed at 39b2f46.

- **C44-1 fidelity holds.** `DegLE` (span of monomials of size ≤ d) is equivalent to real degree ≤ d,
  because the monomials are a basis. `Relevant` is flip-sensitivity. Tao's C44 = sup_d R_d/2^d
  satisfies the hypothesis of `three_halves_le`, so C44 ≥ 3/2 follows.
- **C44-1 matches the paper.** `exists_degLE_all_relevant` gives n + 2 = 3·2^(d−1), and Ξ is the
  CHS recursion.
- **C44-1 trust base.** No sorry, native_decide, axiom, extern, or unsafe. Both theorems are in
  `scripts/Axioms.lean`.
- **C44-2 reduction (`wdeg2.py`) is correct.** Heavy blocks are pairwise heavy, so
  G = A + Σ u_j B_j. Flipping u_j forces B_j ∈ {0,±1}, and from that exactly one piece is ±1 at each z.
- **C44-2 encoding is correct.** Degree caps, relevance, and the minimal-heavy-set derivative
  constraints are all right.
- **C44-2 enumeration (`weight_vectors`) is complete.** Its only pruning, Σ w·2^w ≤ d·2^d, is a valid
  necessary condition: substitute parities, then use the influence bound.
- **Recount from the logs.**
  - d = 5, ≤ 9 blocks: 127/127 infeasible.
  - d = 6, ≤ 9 blocks: 361/361 infeasible.
  - d = 6, 10 blocks: 167/172 infeasible.
  - wdeg2 recheck: 89/89 agree. SCIP: 51 agree (35 of them are all the ≤ 6-block d = 5 shapes).
- **Auditor's own brute force** (full Fourier test): no ≤ 4-block shape is feasible. The CHS
  controls are feasible.
- **Status of C44-2.** Solver verdicts, with no certificates exported.
- **Conditions (wording).**
  1. Ledger row "R_d ≥ 2R_(d−1)+2 … Lean-checked" overclaims, because only Ξ_d is formalized.
  2. ACHIEVEMENTS "searched every way …" must name the block-composition class and say these are
     solver verdicts.
  3. README d = 5 10–11-block row: the committed logs give 80 ruled out / 14 undecided (w5d.log is
     cited but missing).
- **Novelty.** "Appears to be the first formal proof" is acceptable. No formalization found:
  formal-conjectures has none, and Pinho's repo states none.

---

## 2026-11-26 · PR #23 (Lean proof of C37-1, `Lab/C37/Degree4.lean`; round-2 (14,5) results; C37 paused) · **pass, conditional on CI green**

Internal audit, outside review welcome. Reviewed at 8c200bd.

- **Statement fidelity: acceptable as is.** `no_degree4_sensitivity10` rules out integer multilinear
  coefficients `c` on 10 variables satisfying four conditions: `c ∅ = 0`, `c {i} = 1`, `c S = 0` for
  `|S| ≥ 5`, and `0 ≤ ∑_{S⊆x} c S ≤ 1` at every point. Each Boolean `q` has a unique such `c`
  (Möbius inversion gives integer coefficients), and degree is defined as max `|S|` with `c S ≠ 0`.
  So this is Koshta's normalized statement (n = 10, fully sensitive point 0, `q(0) = 0`).
  The constraints are pointwise Boolean ones, not just the averaged LP.
- **Not formalized, recorded as notes:**
  - the existence half of Möbius inversion
  - the standard WLOG reduction from "s(f) ≤ 9 for every degree-4 f" to this normal form
  - Suggested ledger wording: "Lean-checked in normalized coefficient form".
- **Trust base.** No sorry, admit, native_decide, axiom, extern, unsafe, opaque, custom syntax, or
  set_option. `#print axioms` was added to `scripts/Axioms.lean`.
- **Proof.** It matches the audited C37-1 certificate: the (8,2) split, `linarith` reaching
  `3·Cp(1,2) = 14`, which agrees with `audit/c37_own_cert.py`.
- **Search results.** I recounted the result files. Level 2: 77 infeasible, 71 feasible, 99
  undecided of 247. Rerun: 1 infeasible, 6 feasible, 2 unknown of 9. No new claims. The withdrawn
  buggy run is disclosed. "Paused" is justified.
- **Condition.** At review time the PR conflicted with main in `Lab.lean` and `scripts/Axioms.lean`
  (trivial append conflicts), so CI had not run. The pass applies once the Lean workflow is green.

---

## 2026-11-25 · Claim C37-1 (short proof of Koshta's degree-4 theorem, draft PR #5, 2186ff5) · **pass with notes**

**Statement fidelity.** Koshta 2026 as listed on Tao's optimisation-constants page (37a): there is no
q : {0,1}^10 → {0,1} with deg q ≤ 4, q(0) = 0, q(e_i) = 1. C37-1 claims exactly this. This implies every
degree-≤4 Boolean f has s(f) ≤ 9: shift a maximally sensitive point to 0, negate if needed, and restrict
to 10 sensitive coordinates (restriction keeps the function Boolean and does not raise degree).

**Certificate.** Rebuilt from the definitions without PR 5's code:
- Own LP (`audit/c37_find_own_cert.py`, scipy): with the (8,2) split the feasible region of the
  orbit-sum LP is a single point; every orbit sum is pinned, including C[1,2] = 14/3 (also
  C[3,0] = 98/3). The 9+1, 7+3, 6+4, 5+5 splits are feasible, so the (8,2) split is what does the work.
- Own exact certificate (`audit/c37_own_cert.py`, standard library, exact fractions): 8 multipliers
  for C[1,2] ≥ 14/3 and 9 for C[1,2] ≤ 14/3 (17 in total, different multipliers from PR 5). Changing
  one multiplier makes it fail.
- PR 5's file `results/cert_n10_d4_split8_2.json` re-verified with the Auditor's own forms
  (`audit/c37_verify_pr5_cert.py`): lower and upper combinations each reduce to ±C[1,2] + 14/3 ≥ 0.

**Notes (non-blocking).**
1. Novelty: Pinho (hexagonmath 2610.00694, Oct 2026) says his rational lattice packet "reproves"
   B4 ≤ 9. Before calling ours new, compare with his certificate and with Wellens 2022.
2. The certificate is written in terms of class counts N(i,j); a two-line derivation of why the
   orbit sums C[a,b] are integers and why N(i,j) is affine in them would help outside readers.

## 2026-11-25 · Claim C37-2 (symmetric (14,5) exclusions, PR #5) · **not auditable yet**

CP-SAT "infeasible" verdicts only, with no exported certificate. Stays draft until each group comes
with an exact certificate (e.g. an LP/ILP infeasibility proof or a DRAT/VIPR proof) the Auditor can
recheck.

---

## 2026-11-25 · Claim 757-3 (Erdős #757 `9/17 ≤ sSup`, conditional on Henning–Yeo, 514abb3) · **pass with notes**

*Internal audit, outside review welcome.* Reviewed `Lab/Erdos757/LowerBound.lean`. Every type below
was checked with `#check`/`#print`, not taken from docstrings.

**Statement fidelity.**
- `isAdmissible_nine_seventeenths : HenningYeoBound → Erdos757.IsAdmissible (9 / 17)`
- `nine_seventeenths_le_sSup : HenningYeoBound → 9 / 17 ≤ sSup {c | Erdos757.IsAdmissible c}`
- `erdos_757_lowerBound_of_henningYeo : HenningYeoBound → ∀ {_A : Set ℝ}, 1 / 2 < sSup {c | Erdos757.IsAdmissible c}`

All three use upstream `Erdos757.IsAdmissible` and `IsSidon` without shadowing. The third has the
upstream type of `erdos_757.variants.lowerBound` (including the unused `{A}` binder), with
`HenningYeoBound` added as a hypothesis. `Is45 A` is literally the upstream condition
`∀ B ⊆ A, B.ncard = 4 → 11 ≤ (B - B).ncard`; the Auditor checked this by `rfl`. Boundedness for
`le_csSup` comes from 757-2 (`FourSevenths.admissible_le`), so there is no junk-`sSup` issue.

**`HenningYeoBound` is no stronger than the published theorem.** The source is Henning–Yeo, Graphs
Combin. 37 (2021) 867–890. The abstract says: no subhypergraph isomorphic to AG(2,3) minus two
vertices ⇒ 17τ ≤ 5n + 3m. Ma–Tang Thm 5.3 restates it as "3-uniform linear, no subhypergraph
isomorphic to F₇". The Auditor read the abstract and Ma–Tang's restatement, but not the paywalled full
text of HY Thm 7. The Lean hypothesis asks for:
- 3-element edges, which is 3-uniform;
- pairwise intersection ≤ 1, which is linear;
- `F7Free`.

It allows isolated vertices (V ⊇ ⋃E). Those only add 5 per vertex to the right-hand side, so this is
implied. Multi-edges cannot occur (`Finset`), and linearity forbids them anyway.

Induced vs non-induced: Lean excludes every not-necessarily-induced copy, which is the narrower
hypergraph class, so the result is implied under either reading. In fact the two readings coincide
for linear hypergraphs. The 6 pairs of {0..6} that F₇ leaves uncovered (14, 16, 23, 25, 36, 45)
contain no triangle, so no linear hypergraph can add an edge inside a copy of F₇.

**`HenningYeoBound` is not false or vacuous (brute force, `audit/erdos757_lower/hy.c`).** The search
covered every labeled linear `F7Free` 3-uniform hypergraph on exactly n vertices, n = 3..9, with exact
τ computed by subset bitmasks:

| n | hypergraphs | violations | min slack 5n+3m−17τ |
|---|---|---|---|
| 7 | 5,176 | 0 | 2 |
| 8 | 190,417 | 0 | 4 |
| 9 | 15,663,980 | 0 | 1 |

Smaller n also gives 0 violations.

Control run with the F₇ filter switched off:
- n = 7: exactly 420 violations, which are the 420 labeled copies of F₇ (slack −1).
- n = 8: 840 violations (AG(2,3) minus a point, slack −4).

So the filter removes exactly the known extremal obstructions and nothing else. A second, independent
Python implementation (`audit/erdos757_lower/rand.py`) ran 4,917 random greedy linear F₇-free
hypergraphs on 9–14 vertices: 0 violations, min slack 1. The same script confirms that AG(2,3) minus
two points has 5 edges and is a copy of F₇.

**`F7Free`.** Injective `g : Fin 7 → α` with edges 012, 034, 056, 135, 246 all in E is exactly
"contains a (non-induced) copy of F₇". The edge list matches Ma–Tang Fig. 1, and AG(2,3) minus two
points gives this structure (see the check above).

**Proof hygiene.** `scripts/check_no_sorry.sh`: "No sorry found." `scripts/check_axioms.sh`: "Axiom
audit passed". All three theorems, `apEdges_F7Free` and `apEdges_linear` use only
[propext, Classical.choice, Quot.sound]. `HenningYeoBound` is a `def … : Prop` used only as a
hypothesis, not an `axiom`/`opaque`. The file is imported by `Lab.lean`.

**Notes (non-blocking).**
1. Wording elsewhere should always say "conditional on Henning–Yeo". Upstream's docstring credits
   `1/2 < sSup` to [GyLe95] unconditionally, but this file does not formalize that proof. It reaches
   `1/2 < sSup` only through HY.
2. Tie the wrapper to upstream by type:
   `example : HenningYeoBound → type_of% @Erdos757.erdos_757.variants.lowerBound := @erdos_757_lowerBound_of_henningYeo`.
3. The docstring citation "(Gyárfás–Lehel, Prop. 2.6)" for F₇-freeness was not checked against
   GyLe95. Ma–Tang cite it as their Lemma 5.2 from [5]. Either way the Lean proof of `apEdges_F7Free`
   does not depend on it.
4. The brute-force check is evidence, not proof. The hypothesis rests on the published,
   peer-reviewed HY theorem, whose full text the Auditor did not read.

## PR 21: Erdős #1186 claims 1186-1 (27/242) and 1186-2 (479/4356), 2026-11-26

Auditor: independent subagent (Claude Opus 5.5), did not write the work, used none of the authors' code.
**Verdict: both PASS WITH NOTES.**

- **Exact values, different method.** `audit/erdos1186/clip.py` cuts the unit square into exact rational
  polygons along u + i t = m/K (Fractions, shoelace areas; no strips or midpoint rule). Cells 8 / 30 / 66
  for K = 1 / 2 / 3, areas sum to 1. Lu–Peng's B20 gives exactly 17/150 in all 8 classes mod 20;
  cert_22_2 gives 27/242 in all 10 classes mod 22; cert_44_3 gives 479/4356 in all 20 classes mod 44;
  the one-string rule in the README reproduces all 10 tables of cert_22_2.
- **Brute force on real primes** (`audit/erdos1186/bf.c`, checked against a naive counter at p = 409):
  every residue class at p just above 20000 and 100000; |p · (m4 − limit)| ≤ 0.14 (b = 22) and ≤ 0.016
  (b = 44), constant from p ≈ 1000 to 100000, so the error falls like 1/p.
- **PROOF.md** reduction correct: Lu–Peng convention (d = 0 included), y_i ≡ a + i d − r k_i (mod b),
  convex cells, lattice-point estimate, O(Kp) boundary points; every prime p > b has a unit residue and
  both certificates cover all units.
- **Fidelity:** normalisation m4 = 2 δ̃_4 confirmed against Lu–Peng and erdosproblems.com/1186.

Notes:
1. Fixed in this PR: "approach the limit from below" was false (sign depends on the class).
2. **Novelty: not a record.** A public GitHub project (Marquardt, incrediblecrab/erdos-problems `p1186`,
   2 Nov 2026, unrefereed) has m4 ≤ 0.109645 from circle colourings. Our bounds still beat the
   published 17/150 and use a different kind of colouring, but must not be called the best known.

## PR 22: Erdős #1186, combining with Marquardt is empty (negative result), 2026-11-26

**Verdict: PASS WITH NOTES** (in-house Auditor, independent subagent with its own scratch code).

- Algebra of the dilation x -> b⁻¹x mod p checked by hand: floor(bK·y/p) = tK + floor(Kx/p) with
  t = (−s·r⁻¹) mod b; the dilation is a bijection sending 4-APs to 4-APs, so counts agree exactly for each p.
- 8 random (b, K, G, p) cases (b up to 12, p 401 to 829): pointwise identical and identical full mono-4-AP counts.
- `equiv_check.py` reproduces 479/4356 exactly; `search2/rc.c` reproduces Marquardt's 2998-word value to 1e-16;
  own brute force at p = 30011 agrees to 5e-8.
- Prose: no record or optimality claim; Marquardt credited; correction of PR 21's "new kind" wording accurate.
- Also corrects audit note 2 of PR 21 above: our colourings are *not* a different kind; they are special cases of his.

Notes, all fixed in this PR: arc-count typo (18 to 62, not 64); "another way" wording in ACHIEVEMENTS;
underived statements now marked "derived, not written up" / "numerically"; exact recomputation is for r = 1 only.

## 2026-11-26 · Claim 757-4 (Erdős #757 `9/17 ≤ sSup`, unconditional; Henning–Yeo Theorem 6, PR 27) · **pass with notes**

In-house Auditor (independent subagent).
- Statement fidelity: `erdos_757_lowerBound` has exactly the upstream type of
  `erdos_757.variants.lowerBound` (checked by `example`), `nine_seventeenths_le_sSup_unconditional`
  and `henningYeoBound` take no hypothesis. `F7Free` (5 lines of AG(2,3) minus two points) is not
  vacuous and is proved for the real AP hypergraph; `isoEdges`/`wt`/`Theorem6Bound` match the paper.
- Trust surface: no sorry/axiom/native_decide/implemented_by/extern/unsafe/opaque in `Lab/` outside comments.
- `scripts/Axioms.lean`: `theorem6`, `nine_seventeenths_le_sSup_unconditional`, `erdos_757_lowerBound`
  depend only on propext, Classical.choice, Quot.sound. Local leanchecker on all new modules passed (≤ 7.4 GB).
- Notes (fixed in this PR): ledger said "Theorem 6 in full"; only the bound (first half) is proved,
  the strict part in the corrected weaker form; status line updated after this audit.

## 2026-11-28 · Claim IDC-1 (Henning–Yeo identifying vertex cover conjecture, Wang's `H_{t,r}`, PR 51) · **pass with notes**

In-house Auditor (independent subagent).
- Statement fidelity: `IsIdCover` (covers every edge, equal traces force equal edges) and `idCoverNumber` (sInf over a
  nonempty set, `isIdCover_univ`) match Henning–Yeo; `HenningYeoConjecture` is the full bound over all finite graphs in ℚ.
  `adjB`/`H` match Wang's `H_{t,r}` (non-edges checked by `decide`). Main theorems also give connectivity and `Δ = t + r`.
- Trust surface: no sorry/axiom/native_decide/implemented_by/extern/unsafe/opaque. `#print axioms`: propext,
  Classical.choice, Quot.sound only. `leanchecker` passed.
- Own brute force: `τ_D = n − 1` and excess `(t−1)(r−1)/(Δ²+1)` for six `(t, r)`; `t = 1` or `r = 1` give equality.
- Notes (fixed in this PR): ACHIEVEMENTS wording (the excess is fractional, 7 vs ≈ 6.94), "Internal audit" line,
  ledger margin wording and status.

## 2026-11-28 · Claim SAT-1 (TxGraffiti μ* ≤ H, friendship graphs, Gupta Thm 1) · **pass**

In-house Auditor (independent subagent).
- Statement fidelity: `IsMatching`/`IsMaximalMatching` standard; `saturationNumber` is `sInf` over sizes (every finite
  graph has a maximal matching, so a true minimum); `harmonicIndex` sums `2/(d(u)+d(v))` over `edgeFinset` in ℚ;
  `TxGraffitiConjecture` = connected with ≥ 2 vertices. `F`/`adjB` is exactly `F_k`.
- Trust surface clean; `#print axioms` on the four main theorems: propext, Classical.choice, Quot.sound only.
- Own brute force `k = 1..6` (exact fractions): μ* = k, H = 2k/(k+1) + k/2, counterexample iff k ≥ 4.
- Optional note: the 9-vertex minimality is Gupta's computation, not proved in Lean (docstring attributes it).

## 2026-11-28 · Claim BOND-1 (Teschner's bondage-number conjecture, Yavari's 18-vertex graph) · **pass with notes**

In-house Auditor (independent subagent).
- Statement fidelity: `IsDominating`, `dominationNumber`, `bondageNumber` (strict increase of γ), `TeschnerConjecture`
  (nonempty edge set, ℚ comparison with `maxDegree`) faithful; the `sInf` sets are shown nonempty, so nothing rests on
  `sInf ∅ = 0`. Edge list matches the paper; `nb` checked by `mem_nb`; certificate data `Ls` re-validated by `validL_eq`.
- Logic of `isDominating_of_survB`, `dominationNumber_delete_le` (repeated sorted indices cover |F| < 4),
  `seven_le_dominationNumber_F5`, `bondageNumber_eq` checked.
- Trust surface clean; axioms propext, Classical.choice, Quot.sound only; leanchecker exit 0 on sampled modules.
- Own brute force: cubic, connected, bipartite; γ = 6 (297 minimum sets); γ(G − F) ≤ 6 for all 17,550 four-edge F;
  γ(G − F5) = 7.
- Notes (fixed in this PR): comment explaining `GPart0`'s import of `QPart19` (single import chain for CI memory);
  `explorer/bondage/gen_quads.py` committed with the Lean files.

## 2026-11-28 · open-problems-lab PR #53 (FW-4: `D_8 ≠ U_8`, `D_9 ≠ U_9`, `Lab/FibWalk/UpOnly/`) · **pass with notes**

In-house Auditor (independent subagent).
- Statements: `gapSet_ne_uo8/uo9 : gapSet IsDown ℓ ≠ gapSet IsUp ℓ` (ℓ = 8, 9) use the unchanged FW-1 definitions.
  `up_only_mem_up8/9` (17 ∈ U_8, 25 ∈ U_9) come from a `decide +kernel` witness via the audited `isUp_iff_ut`.
  `up_only_not_mem_down8/9` cover all k: a kernel table for d_k < 105, and a generated case tree with window
  lemmas for d_k ≥ 105.
- Independent recomputation (exact integers, n ≤ 10^6): the representation is unique; up-integers 25…42 are 9
  consecutive (span 17) and 30…55 are 10 consecutive (span 25); no 9 (resp. 10) consecutive down-integers span 17
  (resp. 25). Side observation: ℓ = 8 also has 27 ∈ D_8 \ U_8.
- Trust: no sorry, admit, axiom, native_decide, implemented_by or unsafe in the new files. Axioms are propext,
  Classical.choice, Quot.sound. `leanchecker` passes on L8Main, L9Main, Shift13 and all five Patterns modules.
- Shift13: θ₇ = (17φ−26)/5 satisfies θ₇√5φ⁶ = φ⁵+1 (checked by proof and numerically). `shift'` applies with
  j = 7 because down N ≥ 105 has t ≥ 8 (`eight_le_of_rep`).
- Notes (fixed in this PR): (a) "n down iff {φn} < c(n)" was called exact; it is now marked heuristic and checked
  numerically only. check_rule.py checks only the per-family rule, and the "families tile without gaps" sentence was
  wrong as written. (b) "max D_ℓ = max U_ℓ for every ℓ checked" fails from ℓ = 115 at the cutoff; now restricted.
  (c) The list of Lean-proved ℓ in valleys.md now includes 9. check_rule.py is now described as "high-precision".
- No claim that infinitely many ℓ is proved; the ℓ = 12…300 differences are marked as evidence.


## 2026-11-28 · Claim TH-1 (all-n exact codegree conjecture for tight Hamiltonian cycles, Ferudun's H_k, k = 3, 4, 5) · **pass with notes**

In-house Auditor (independent subagent).
- Statement fidelity: `codegree`, `window` (indices mod `n`), `HasTightHamiltonCycle` (bijection `Fin n → V`),
  `CodegreeConjecture` (k ≥ 3, n ≥ k + 1, k-uniform, bound `(n − k + 3)/2` in ℕ: no truncation since n ≥ k + 1)
  faithful to RRS 2011 Conj. 1.1; `Dface` is Ferudun's D′ shifted by one; `E k` is exactly `H_k`. Not vacuous.
- Logic of `no_tight_cycle`, `codegree_E_eq`, `forced5` (cases 7–8 vacuous), `H_counterexample` checked. The kernel
  checks the conclusion of Lemma 2.4 over every apex position set, independent of the paper's gap-vector proof.
- Trust surface clean; axioms propext, Classical.choice, Quot.sound only; all 8 files compile from source.
- Own brute force: k = 3, 4, 5 give 25, 50, 96 edges, min codegree 3 = bound, 0 tight Hamiltonian cycles.
- Notes (fixed in this PR): minimality of `H₃` attributed to Ferudun's search; "modeled on Lemma 2.4" wording; Zhang
  citation clarified; "Internal audit" line.

## 2026-11-28 · Claim GHT-1 (Goddard–Henning Conjecture 32, Kwon–Park–Sano's 36-vertex triangulation) · **pass with notes**

In-house Auditor (independent subagent).
- Statement fidelity: planar triangulation = straight-line planar drawing (AB-1's `StraightLinePlanar`) plus exactly
  `3n − 6` edges, `n ≥ 4`; conclusion in the partition form, implied by the original colouring form. Not vacuous.
- Graph: rebuilt `B` from the paper's TikZ edge list of `G₁₄` and the Section 3 gluing; identical to `edges`
  (36 vertices, 102 edges). The integer drawing re-checked exactly (no crossings or overlaps).
- Logic of `partnerColoring_of_partition`, `lemma31` (hypotheses parsed: exactly the 36 edges of `G₁₄`, `N(v₃)`,
  `N(v₅)`, `N(v₉)`, partner edge `v₀v₂`), `nbr_i_j`, `no_partner_coloring_B`, `triangle`, drawing proof,
  `card_edgeFinset_B` checked. `set_option synthInstance.*` in Lemma.lean only raises instance-search limits.
- Trust surface clean; axioms propext, Classical.choice, Quot.sound only.
- Own brute force: Lemma 3.1 over all 4^14 colourings of `G₁₄`; `B` has 41,472 proper 4-colourings, 0 partner
  colourings, and 0 colourings in partition form (tested directly).
- Notes (fixed in this PR): ACHIEVEMENTS says only `n = 36` is formalized, "Internal audit" line, clearer wording;
  audit script docstring corrected.

## 2026-11-28 · Claim LR-1 (Chow–Rimanić lonely runner conjecture over function fields, Hu's 13 polynomials) · **pass with notes**

In-house Auditor (independent subagent).
- Statement fidelity: `fracCoeff` (coefficient of `T^{-m}` in `αf` is `∑ f_j α_{m+j}`), `lonelyNorm` (`2^{-m₀}`,
  `m₀` least with nonzero coefficient), `delta` (`sSup` of a nonempty bounded set, so a true supremum; the proof
  only uses `csSup_le`). Checked against the original (arXiv:1711.01207v2): `1 ≤ |F| < (q^{k+1}−1)/(q−1)` implies
  `δ(F) ≥ q^{-k}`; `q = 2`, `k ≥ 1` only weaken the formal statement.
- `tbl` is exactly the paper's `F*`. Logic of `coeff_poly`, `fracCoeff_poly`, `cover`, `exists_small` (index
  shift), `delta_Fstar_le` checked.
- Trust surface clean; axioms propext, Classical.choice, Quot.sound only.
- Own brute force (Laurent multiplication): max over `α` of `min_f ‖αf‖` is exactly `2^{-4}`; multiplicity table
  {1: 83, 2: 26, 3: 15, 4: 2, 7: 1, 13: 1} reproduced; `α = T^{-4}` attains `2^{-4}`.
- Notes (fixed in this PR): ACHIEVEMENTS wording (speeds over any finite field; "in one case"), "Internal audit"
  line; ledger nonemptiness note; audit script simplified.

## 2026-11-28 · open-problems-lab PR #57 (EJ-1..4: Edmonds–Johnson, `A₆`, `A₆⁺`, `A₇`, `Lab/EdmondsJohnson/`) · **pass with notes**

In-house Auditor (independent subagent).
- Statements: `poly`, `chvatalClosure` (all `w ∈ ℤⁿ`, all real valid `δ`), `integerHull`, `HasEJProperty` match
  Del Pia §1; `IsTHM` matches the paper's definition. `A6`, `A6plus`, `A7` match §1/§6 entry for entry; `A₆`'s
  data match (3). Nothing vacuous.
- Logic: `mem_chvatalClosure_of_witness`, `mem_chvatalClosure_of_int` (`3k ≤ w·y + 2 ⇔ k ≤ ⌈w·y/3⌉`),
  `integerHull_le` and `isTHM_of_certs` (`Tuple.sort`, `inv_submatrix_equiv`, kernel vector ⇒ det 0,
  `SN = 2I ⇒ S⁻¹ = N/2`) are correct; table sizes right (791 for `A₇`).
- Trust: no sorry, admit, axiom, native_decide, implemented_by or unsafe; axioms propext, Classical.choice,
  Quot.sound; leanchecker exit 0 on sampled modules.
- Own recomputation: `z ∈ P`, `z ∉ P_I` (LP over integer points), no violated `{0,½}`-cut, no violated CG cut for
  `w ∈ [-3,3]⁶` / `[-2,2]⁷`, THM by exact inverses, minor closures 3,387 / 4,873 / 5,155 (without the empty
  matrix), no `A₃`/`A₄`, none of the three a minor of another.
- Notes (fixed in this PR): PR title no longer says "counterexamples in Lean" (no-minor clause is not Lean);
  EJ-3 credits the claims to Del Pia §6 (our proofs and data, not new results); `<` → `≤` and a softened
  generality sentence in the ledger; EJ-4 counts say they include the empty matrix; Axioms re-run after merging
  main.

## 2026-11-28 · Claim QC-1 (Sra's quantum coupon-collector conjecture, Count ex Machina's n = 6 witness) · **pass with notes**

In-house Auditor (independent subagent).
- Statement fidelity: `couponMatrix` is the alternating sum over nonempty `S ⊆ Fin n` with sign `(-1)^(|S|+1)`,
  the same as the MathOverflow form; `SraConjecture` quantifies over all `d` and `n ≥ 1`, with Mathlib's
  `Matrix.PosDef` (symmetric, `xᵀMx > 0`) as hypothesis and conclusion. Every subset sum is positive definite, so
  `Matrix.inv` is the true inverse. Not weakened, not vacuous.
- Witness data (`u`, `w`, `ε = 1/100`, `v = (4,1,3)`) matches the paper's source exactly.
- Logic of `sol_spec`, `qval_neg`, `X_eq`, `X_posDef`, `sum_X`, `inv_mulVec`, `quadratic_form_eq`,
  `counterexample`, `not_sraConjecture` checked.
- Trust surface clean; axioms propext, Classical.choice, Quot.sound only; kernel re-check passed.
- Own exact computation (separate Gaussian elimination): `vᵀQ₆v ≈ −95.0957`, agreeing with
  `audit/quantum_coupon_check.py`.
- Notes (fixed in this PR): ledger says "facet-averaging argument" for `n ≤ 5`, and that the formal statement is
  quantified exactly as posed.

## 2026-11-28 · Claim NY-1 (Simons workshop Problem 4.6(b), Colbrook's SDD Nyström counterexamples) · **pass with notes**

In-house Auditor (independent subagent).
- Statements: `nuclearNorm` (`tr √(AᴴA)` via `CFC.sqrt`), `nystrom` (subtype submatrices, `Matrix.inv`; `0` for
  `S = ∅`), `nystromError` with `K = (L+γI)⁻¹`, `IsSDD` and `DiminishingReturns` match Colbrook's definitions and
  (5); `SDDDiminishingReturns` quantifies over all `n`, positive definite SDD `L`, `γ > 0`. Not vacuous.
- Problem wording (arXiv:2602.05394 §4.1.5) is only "submodularity of the nuclear Nyström error"; read as
  diminishing returns (as Colbrook and the report's later update do). Its "excludes the empty set" remark allows a
  stricter nonempty-base reading, which the `A = ∅` witness alone does not cover.
- Logic of `nuclearNorm_of_posSemidef` through `not_sddDiminishingReturns` checked; trust surface clean; axioms
  propext, Classical.choice, Quot.sound only; leanchecker exit 0.
- Own computation (exact Gauss–Jordan and singular-value sums): `47/51, 9/16, 9/16, 1/5`, difference `−7/2040`;
  Colbrook's `L₄`, `A = {3}`: `−7/20400`.
- Notes (fixed in this PR): ledger explains both readings; we then also formalized Colbrook's strictly SDD `L₄`
  with nonempty base `A = {3}` (`not_strictSDDDiminishingReturnsNonempty`, same certificate method), so both
  readings are now covered. The Auditor re-checked the extension (data equal to Colbrook's `L₄`, proofs, axioms,
  leanchecker): pass.

## 2026-11-28 · open-problems-lab PR #61 (Edmonds–Johnson Question 6.1 attempt, notes only) · **pass with notes**

In-house Auditor (independent subagent).
- `gsearch.zsearch` is sound for THM matrices: Lemma 3.2 extends to slack `1/t` (an odd tight set has ≥ 3 sides, so
  slack sum ≥ 3/t ≥ 1 for t = 2, 3); data construction gives every other side slack ≥ 1 with integral data.
  Exact re-check of the `A₆⁺` and `A₇` witnesses against all `{0,½}`-cuts. `ej.py` enumerates the whole mod-2 kernel,
  so its closure is exactly `P'`.
- `matrix_from_graph` encodes `E(X)` by the weighted graph; 273 random outputs all THM.
- Spot-check: `minortest.py A6p 0 50` (97 classes) finds no failure; class counts 3,364 / 4,850 / 5,146 match.
- Notes say "evidence, not proof" throughout. Hygiene clean (no private paths, links or emails).
- Notes (fixed in this PR): an empty integer hull now counts as a failure and no longer ends the search; a
  closure-limit result prints as undetermined (none occurred in the logged runs); dead code and duplicate imports
  removed; run-location, floating-point LP and t = 2 extension stated; the control is described as ruling out false
  positives only; Lean-scoping counts marked as estimates.

## 2026-11-28 · Claim OT-1 (Erveš–Tepeh conjecture on (1,2)-domination, graph H(1) of Knor–Sedlar–Škrekovski) · **pass with notes**

In-house Auditor (independent subagent).
- Statements: `IsOneTwoDominating`, `gammaOneTwo` (`sInf`, nonempty by the witness `S0`), `IsInducedTwoRegular`,
  `cInd` (sup over all sets) match the paper's definitions; `n + 4 ≤ 2 * cInd G` is `c_ind ≥ n/2 + 2`; the added
  `Connected` hypothesis only weakens the conjecture. Not vacuous: `H` is connected (BFS tree), cubic, `2·12 = 20 + 4`.
- Graph: own builder from the paper's definition of `H(k)` (k = 1, different vertex order) gives exactly the 30 Lean edges.
- Own computation (brute force over 2^20 sets): `γ₁,₂ = 13` (84 minimum sets), `c_ind = 12` (26 maximum sets).
- Logic: the `γ₁,₂` search split covers all 2^5 branches on `b0..b4`; bridging lemmas `domCond_of`/`indCond_of`
  checked; no sorry/axiom/native_decide; axioms propext, Classical.choice, Quot.sound only; leanchecker exit 0.
- Note (fixed in this PR): the paper numbers theorems with one global counter, so the target is Conjecture 2, the
  trilobite conjecture is Conjecture 3 and `H(k)` is Definition 5; ledger, docstrings and scripts corrected.

## 2026-11-28 · Claims NCI-1, NCI-2 (explicit small counterexample to the NCI conjecture) · **pass with notes**

In-house Auditor (independent subagent).
- Paper (2608.27416v2, §§2–8) read in full. Lemma 5.1 holds for any lattice. The proof of Lemma 6.1 uses only the
  leaf-label types, `μ(b) = 0`, level 3, `L` = line and `M = 𝔪(ℓ)`, never `w`. The construction needs
  `C(w,2) ≥ p−1` (pairs distinct and covering `𝔪(ℓ)`) and `w ≤ p−2` (Remark 3.4). `w = 13`, `p = 79` meets both,
  with all 78 marked pairs used.
- Own brute force of `P_{p,𝔪}` with the explicit marking rule at `p = 7, w = 4` and `p = 11, w = 5` (all pairs
  used, as at `p = 79`): lattice, levels, `μ` (a: −1, c: +1, b: 0, `μ(⊥)` matches the formula), gadget
  `L` = line and `M = 𝔪(ℓ)`, every element a meet of level-1 elements.
- Marking: `|𝔪(ℓ)| = 13` on all 6,320 lines; point degrees 13 (5,214 points) and 14 (1,027), so `d = 14`.
  For `p = 67`: `d = 13`.
- Window lemma for any `2 ≤ k ≤ p²` (including the `−` case), secant injectivity, the quadratic inequality and the
  summed identity all checked by hand; Step 3 also checked on random `T` in `AG(2,79)`.
- Exact integers: every `s ∈ [161, 320]` is excluded (`t` = 3/4/5). With the paper's `w = 14` the window fails, so
  `w = 13` is essential. `p = 67`: forbidden sizes exactly 158..231. The left-linear step holds because Lemma 6.1
  keeps the tree shape and sends c, ⊥ and ∅ leaves to ∅. Element counts 505,523 and 309,743.
- arXiv search (2026-11-28): no later work; v2 is current; Walz's proof is tower-type and probabilistic. "First
  explicit" is supported, with a date qualifier.
- Hygiene clean. Checker: `audit/nci_check.py`.
- Notes (fixed in this PR): conditions on `w` named instead of "never the value of `|𝔪(ℓ)|`"; "first explicit"
  qualified; the paper's bound given as "about 10¹⁵"; left-spine sentence added to the NCI-2 argument; LP-dual remark
  softened (floating point, not part of the proof); `lattice.py` described as using random markings; Python
  dependencies listed; `__pycache__` not committed; audit status recorded in `ledger/nci.md`.

## 2026-11-28 · Claim KR-1 (Karp's Conjecture 6, Koide's (1+z)^6(1+18z)^3 counterexample) · **pass with notes**

In-house Auditor (independent subagent).
- Statements: `asc`, `F`, `D` (entry `(i,j)` = `F(x+j-i)`), `P = n!·[zⁿ]D` match Karp's §4 (arXiv:1203.1482); the `n!`
  does not move zeros. `RealRootedNonpos` implies `PF_∞` (Aissen–Schoenberg–Whitney, stated by Karp in §5), the
  direction a disproof needs; extra hypotheses (f ≥ 0, support in `0..n`, `P ≢ 0`) only weaken the conjecture.
  Not vacuous: Koide's `f` meets all hypotheses and `P(0) ≠ 0`.
- Own computation (separate exact Leibniz-determinant script): agrees with `1451520 (x+2) q(x)` at 25 rational
  points (degree ≤ 9, so the identity holds); `disc q = −10054115528626434151`. `audit/karp_check.py` passes,
  including Kielhorn's `C(11,k)` example.
- Logic: `P_eq`, `exists_nonreal_root`, `not_karpConjecture` sound; no sorry/axiom/native_decide; axioms propext,
  Classical.choice, Quot.sound only; leanchecker exit 0.
- Notes (fixed in this PR): credit Kielhorn's earlier disproof in the module docstring and ledger frontmatter;
  mention that `RealRootedNonpos` also forces `f_0 > 0`.

## 2026-11-28 · Claim LY-1 (Lin's multivariable matrix Young conjecture, Pang's m = 4 counterexample) · **pass with notes**

In-house Auditor (independent subagent).
- Statements: `absM X = CFC.sqrt (Xᴴ X)`; `(A i) ^ (p i)` elaborates to `CFC.instPowReal` (`CFC.rpow`, not a
  monoid power); `≤` is the Loewner order (`Matrix.le_iff`); `List.ofFn A` multiplies `A₁A₂A₃A₄` in order;
  `U ∈ unitaryGroup`; quantifiers ∀ n m A p, ∃ U. Not vacuous; `p_j > 0` vs `p_j > 1` is immaterial for `m ≥ 2`.
- Own computation (numerical, from scratch): `A₁A₂A₃A₄ = [[0, 3√3/8],[0,0]]`, `|X| = 0.6495·A₄`, RHS
  `[[1/2, √3/20],[√3/20, 1/2]]` with `λ_max ≈ 0.5866`; `(3/5)I − RHS` has eigenvalues 0.0134, 0.1866.
  `audit/matrix_young_check.py` (exact `ℚ(√3)`) passes.
- Logic: `rpow_of_idem`, `absM_eq`, `gap_psd`, `not_linConjecture` sound; no sorry/axiom/native_decide; axioms
  propext, Classical.choice, Quot.sound only; leanchecker exit 0.
- Notes (applied): Lin's original text (LAA 2024) was not reachable, so `p_j > 0` and complex `M_n` rest on
  Pang's quote; ledger says so. Pang's tex numbers it "Conjecture 1"; Theorem 1 (m ≥ 4) and Theorem 2 (m = 3).

## 2026-11-28 · Claim DR-1 (Drury permanent conjecture, real case; Chalmers' 8 × 8 counterexample) · **pass with notes**

In-house Auditor (independent subagent).
- Statement: `RealDruryConjecture` matches Conjecture 1.1 of Chalmers (Zhang 2016, Eq. (20)) restricted to real
  PSD matrices; index 0 is the paper's index 1, `B_{k-1,k-1}` paired with `a_1k` for `k = j + 2`; order `n + 2`
  restriction harmless (counterexample uses `n = 6`). Not vacuous.
- Logic: `perRec_eq` (induction from `permanent_succ_column_zero`, proved from `Finset.univ_perm_fin_succ`),
  `Az_eq` (`decide`), `A_posSemidef` sound; no sorry/admit/native_decide; axioms propext, Classical.choice,
  Quot.sound only.
- Own computation (subset DP + Glynn's formula, from scratch): `per A = 1204741248`, `per B = 1193136480`,
  `per B_jj`, minors and `LHS − RHS = 1261300962276352` all agree with the paper, the Lean values and
  `audit/drury_check.py`.
- Notes (applied): the ledger claimed a lower bound 5 for the minimal order; the paper gives only "at most 8".
  Added the every-order-`n ≥ 8` remark.

## 2026-11-28 · Claim DPP-1 (Mariet–Sra feasible-step ascent conjecture for DPP learning) · **pass with notes**

In-house Auditor (independent subagent).
- Statement: objective, `Δ`, `U_i` and step (2.7) match Mariet–Sra (arXiv:1508.00792); `loglik` is `m` times
  their normalized `φ`. "Feasible = new iterate positive definite" is the right reading (Appendix A states the PD
  condition and optimizes it "to find the largest feasible value of `a`"; Prop. A.1 is only sufficient).
- Logic: no sorry/admit/native_decide; axioms propext, Classical.choice, Quot.sound only; `L₀` and observations
  match the source.
- Own computation (sympy, from scratch): `Δ(L₀)` equals the Lean literal, `L₁` equals the source certificate,
  `L₁` PD, log-likelihood −3.9111 → −4.1707. The step stays PD up to `a ≈ 5.4`; at `a ≤ 4` the likelihood rises,
  so under the Prop. A.1 reading (bound ≈ 1.90) this example says nothing.
- Notes (applied): disclose that the source's case file states the Prop. A.1 reading (inconsistent with its own
  `a = 5`) and that the conjecture stays open under it; note "(2.5)" read as (2.7); shortlist says
  "PD-feasibility reading"; "Thm A.10" confirmed against Table 1 of 2608.29595.

## 2026-11-28 · Claim NCI-3 (Lean: the NCI conjecture is false, via P_{79,𝔪}) · **pass with notes**

In-house Auditor (independent subagent).
- Statement read against arXiv:2608.27416v2 §2–3:
  - `mobius` satisfies μ(⊤)=1 and μ(v)=−∑_{u>v} μ(u) (`mobius_eq`); `S v = ↓v`.
  - Leaves are ∅ or `v ≠ ⊤ ∧ μ v ≠ 0`; `+` requires disjoint children and `−` a subset; winning means root `P ∖ {⊤}`.
    This is exactly Definition 3.1.
  - The instances quantified in `NCIConjecture` are subsingletons or forced by the lattice, and `Type` only weakens
    the ∀. Not vacuous: `Fin 2` has a winning tree (checked).
  - Lattice form only. The link to the set-family form (Remark 3.4) is not in Lean, and `ledger/nci.md` says so.
- Lattice `E`:
  - Order as in P_{p,𝔪} with 13 marked points and all 78 = p−1 pairs per line. Meets proved case by case; joins are
    infs of upper bounds.
  - The instance's `≤` and `⊤` agree with `E.Le` and `E.top` by `rfl`. Marking matches `explorer/nci`
    (spot-checked by `decide`). `card_eq` = 505,523.
  - μ(atom) = −1, μ(cc) = 1, μ(bb) = 0 proved.
- Trust:
  - `lake build Lab.NCI.Lattice` succeeds. `#print axioms` for `not_NCIConjecture`, `not_NCIConjectureLeftLinear` and
    `no_winning_plane_tree` shows only propext, Classical.choice, Quot.sound.
  - `leanchecker` replays Plane, DATree and Lattice cleanly.
  - No sorry, admit, axiom, unsafe, implemented_by or native_decide. `maxRecDepth` only limits elaboration and is
    harmless.
- Proof spot-checked:
  - window lemma (including the `−` case);
  - secant bound (at most 14 marking lines per point);
  - incidence identities and the per-line quadratic inequality, with t = 3, 4, 5 covering 161..320;
  - `gadget` via Lemma 5.3 at atom, cc and bb;
  - `toP`, `state_toP`, `valid_toP`, `allAdm_toP`.
- Novelty: no formal NCI refutation found in the AFTD KB (2026-11-28), GitHub code search or web search. The only Lean
  NCI item is an open set-family statement with `sorry` (open-math-agents, mo-467258). The paper's "Claude was used
  to formalize the proofs" refers to the write-up, not Lean.
- Hygiene clean; `check_no_sorry.sh` passes.
- Notes (fixed in this PR): ACHIEVEMENTS now says "in Wilhelm's lattice form"; Lattice.lean and the NCI-3 row state
  `w = 13` instead of Wilhelm's 14. The unused-tactic linter warnings in `le_trans` are cosmetic and were left as is.

## 2026-11-29 · Claim TXG-9 (Lean: TxGraffiti–Davila Conjecture 9 is false, via G14) · **pass with notes**

In-house Auditor (independent subagent).
- Statement read against arXiv:2406.19231v2 §1.1 and §4 (frozen copy in the Demonstrandum repo):
  - `Blue` is the inductive closure of the paper's colour-change rule (a blue vertex whose other neighbours are
    all blue forces its last neighbour); `IsZeroForcingSet` = everything blue; `IsDominatingSet` is verbatim.
  - The paper calls a diamond "a subgraph isomorphic to K4 minus an edge" but defines F-free as induced-free.
    `DiamondFree` forbids any diamond subgraph, the strongest hypothesis, so the Lean conjecture is weaker than
    the paper's under either reading. Vertex type `Fin n` covers all finite simple graphs; the "sharp" clause is
    dropped, which only weakens what is refuted.
  - Not vacuous: `Finset.univ` is a zero forcing set, so `le_csInf` applies; `γ ≤ 4` has the witness
    `{0, 3, 7, 10}`; connected, cubic and triangle-free are proved for `G14`.
  - `G14`'s 21 edges are identical, label for label, to Demonstrandum's `certificate_g14.json` and
    `chain_indep_k2.edges`.
- Trust:
  - `lake build Lab.ZeroForcing.Main` succeeds with no warnings; `leanchecker` replays cleanly.
  - `#print axioms` for `not_davilaConjecture9`, `not_blue_of_fort` and `hit_card` shows only propext,
    Classical.choice, Quot.sound.
  - No sorry, admit, axiom, unsafe, implemented_by or native_decide; `check_no_sorry.sh` passes.
- Proof spot-checked:
  - `not_blue_of_fort` (force step gives `N(v) ∩ F = {w}`);
  - `meets_forts` and `card_ge_of_zf` (the clause list must match `forts` for `h hm` to typecheck), with
    `vec_eq` and `sum_card`;
  - the four-way `b6`/`b13` split of `hit_card`, and the final `omega` step.
- Own computation: `G14` has 2592 forts, exactly 28 minimal, equal to the Lean list. `audit/zero_forcing_check.py`
  gives γ = 4, Z = 7 by brute force over all subsets, independent of forts.
- Novelty: AFTD KB has no Davila, TxGraffiti or 2406.19231 entry (its zero forcing items are about forcing
  polynomials). The Demonstrandum repo has Lean only for Borsuk and Elizalde–Luo; its Conjecture 9 result is
  graded dual-checker (Python plus Rust). This appears to be the first formal proof.
- Hygiene clean.
- Notes (applied): the Main.lean docstring now says Lean proves `γ ≤ 4`, `Z ≥ 7`; claim row status updated and
  ACHIEVEMENTS entry added; the check script notes its edge list matches the certificate; the shortlist diff also
  marks rows 11–13 as PR 87 (correct, unrelated bookkeeping).

## 2026-11-29 · Claim KN-1 (Lean: Koch–Narayan Conjecture 1 is false under both readings of Φ, via G13) · **pass with notes**

In-house Auditor (independent subagent).
- Statement read against arXiv:2511.01719v1, Conjecture 1 (frozen `PaperDraft.tex` lines 145–148 in the Demonstrandum repo):
  - Bipartite is `G.Colorable 2`; no isolated vertices is `∀ v, ∃ w, G.Adj v w`; `IsDominatingSet` is closed-neighbourhood
    domination; `dominationNumber` is the `sInf` of dominating-set sizes; uniqueness is
    `∃! D, IsDominatingSet G D ∧ D.card = γ`; size is `G.edgeFinset.card`; `2 ≤ γ` and `3γ ≤ n` as printed.
  - `mCore` is the printed formula over ℤ with ⌈γ/2⌉ = (γ+1)/2, ⌊γ/2⌋ = γ/2, the min and the sum over `Icc 1 Φ`
    with ⌈i/2⌉ = (i+1)/2. `phiLiteral` is Φ as printed; `phiCorrected` is max(0, n − 3γ − (2⌈γ/2⌉ − ⌊γ/2⌋ + 1)).
    My own transcription reproduces the paper's m(6,2) = 6, m(7,2) = 9, m(10,3) = 15 and the γ = 2 closed forms.
  - By hand, m(13,4) = 8 + 8 + min(1, 3)·5 = 21, with Φ = max(0, −4) = 0 (literal) and max(0, −2) = 0 (corrected).
  - The Lean conjecture is the paper's statement restricted to vertex type `Fin n` with a fixed Φ, so it is implied
    by the paper's statement. Not vacuous: `G13` is proved to meet every hypothesis, with γ = 4 exactly.
  - `G13`'s 22 edges are identical, label for label, to Demonstrandum's `certificate_13_4.json` and its graph6
    `L??CA?oBDwN_~?` (decoded independently).
- Trust:
  - `lake build Lab.KochNarayan.Main` succeeds (also re-elaborated from source with `lake env lean`); `leanchecker`
    replays cleanly.
  - `#print axioms` for `not_kochNarayan_literal`, `not_kochNarayan_corrected`, `gamma_eq`, `unique_mds` and
    `G13_size` shows only propext, Classical.choice, Quot.sound.
  - No sorry, admit, axiom, unsafe, implemented_by or native_decide; `check_no_sorry.sh` passes.
- Proof spot-checked:
  - `dom_facts` (the kernel-checked `nbr_i` lemmas turn domination into the 13 clauses of `search`, which must
    match for `h h0 … h12` to typecheck), with `vec_eq` and `sum_card`;
  - the four-way `b10`/`b12` split of `search`;
  - `gamma_eq` (`le_csInf`, nonempty via `D0_dom`), `unique_mds`, `G13_size` via the handshake lemma, and the final
    `omega` step.
- `audit/koch_narayan_check.py` gives γ = 4 and the single minimum dominating set {0, 1, 8, 9} by brute force,
  with 22 > 21 under both readings.
- Novelty: AFTD KB has no Koch–Narayan or 2511.01719 entry. The Demonstrandum repo has no Lean for this problem;
  its §11 result is graded dual-checker (two Python checkers plus a C sweep filter). arXiv is still v1 (checked
  2026-11-29). This appears to be the first formal proof.
- Hygiene clean.
- Notes (applied): claim row status updated and ACHIEVEMENTS entry added; shortlist row 15 says the source has
  Python checkers and a C sweep filter; the "unique smallest counterexample" claim is marked as resting on
  Demonstrandum's single-implementation `geng` sweep. (Demonstrandum's WRITEUP prints the literal Φ(13,4) as
  max(0, −2) where it is max(0, −4); both are 0.)

## 2026-11-29 · Claim SOL-1 (Lean: Solubilizer Conjecture A.1 of 2412.16177v1 is false, via A₅, x a 5-cycle, y = x²) · **pass with notes**

In-house Auditor (independent subagent).
- Statement read against arXiv:2412.16177v1, Conjecture A.1 (frozen `src/main.tex` lines 445–447 in the Demonstrandum
  repo, appendix "Additional Examples → Claude"):
  - `Sol x` is `{y | Group.IsSolvable (Subgroup.closure {x, y})}`; groups are `G : Type` with `[Finite G]`, as the
    paper defines `Sol_G` only for finite `G` (main.tex line 99). "Contains a non-trivial normal subgroup of G" is
    `N.Normal ∧ N ≠ ⊥ ∧ ↑N ⊆ Sol x ∩ Sol y` (normal in `G`, as printed).
  - Both readings of "any two elements" are refuted: `ConjectureA1` (with `x ≠ y`) and `ConjectureA1AllPairs`, linked by
    `allPairs_imp`. The Lean statements are special cases of the paper's, so refuting them refutes it. Not vacuous:
    `x ≠ y` is proved, and non-emptiness holds because `1 ∈ Sol z` for every `z` (true in the paper too).
- Trust:
  - `lake build Lab.Solubilizer.Main` succeeds with no warnings; `leanchecker` replays cleanly.
  - `#print axioms` for `not_conjectureA1`, `not_conjectureA1AllPairs`, `closure_x_g` and `one_mem_Sol` shows only
    propext, Classical.choice, Quot.sound.
  - No sorry, admit, axiom, unsafe, implemented_by or native_decide; `check_no_sorry.sh` passes.
- Proof spot-checked:
  - `c5`, `c5sq`, `inv2` evaluate to (0 1 2 3 4), (0 2 4 1 3), (1 2)(3 4), as documented; with Mathlib's
    `(p * q) i = p (q i)`, `x * g` is the 3-cycle (0 1 3).
  - `closure_x_g`: orders 5, 2, 3 via `orderOf_eq_prime`, so `30 ∣ |H|`; index 2 gives normality
    (`normal_of_index_eq_two`), ruled out by simplicity, and otherwise `eq_top_of_card_eq`.
  - `not_solvable_A5` (`IsSimpleGroup.comm_iff_isSolvable`, with `x`, `g` not commuting), `one_mem_Sol`
    (closure {z, 1} = zpowers z), `g_not_mem` (via `topEquiv`) and the final `eq_bot_or_eq_top` split.
- Own computation: Sol_{A₅}((0 1 2 3 4)) has 10 elements and equals N_{A₅}(⟨x⟩) (= D₁₀); every non-identity element of
  A₅ has Sol ≠ A₅. `audit/solubilizer_check.py` passes.
- Novelty: AFTD KB has no 2412.16177 or solubilizer entry. The Demonstrandum repo has no Lean for this problem; its §7
  result is graded dual-checker. arXiv is still v1 (checked 2026-11-29). This appears to be the first formal proof.
  The result is mathematically trivial: besides the disclosed Sol_{A₅}(5-cycle) = D₁₀ (implicit in 2309.09104), the
  characterisation R(G) = {x : Sol_G(x) = G} (Guralnick–Kunyavskii–Plotkin–Shalev 2006) refutes A.1 in every non-abelian
  simple group for every x ≠ 1.
- Hygiene clean.
- Notes (applied): claim row status updated and ACHIEVEMENTS entry added; ledger states the triviality and that the
  "normal in the intersection" variant is not refuted; GAP-search wording softened; the Python script now asserts
  Sol(x) = N(⟨x⟩).
## 2026-11-28 · Claim NCI-4 (Lean: the NCI conjecture is false, via the 238,331-element lattice over PG(2,61)) · **pass with notes**

In-house Auditor (independent subagent).
- Statement: `Lab.NCI.PG.not_NCIConjecture : ¬ NCIConjecture` uses `Lab.NCI.NCIConjecture` from `Lab/NCI/DATree.lean`,
  unchanged since PR #79 (`git diff 1e6acd2 HEAD` touches no file outside `Lab/NCI/PG/`, `Lab.lean`,
  `scripts/Axioms.lean` and docs). No redefinition, no extra hypotheses. A negated ∀ cannot be vacuous: the witness
  is the concrete `E` with the instances `Fintype`, derived `DecidableEq`, `Lattice` (explicit meets, joins as infs
  of upper bounds), `BoundedOrder` and `DecidableRel`; the proof goes through `mobius_bb`, `gadget` etc. stated for
  those instances. `E.card_eq : Fintype.card E = 238331`.
- Lattice: same shape as the audited `Lattice.lean` with incidence `q − l ∈ D` over `ZMod 3783`; 12 marked points
  `l + Dl[0..11]` per line and 61 of the 66 pairs (all but `(0,j)`, `j ≤ 5`), so μ(bb) = 1 − 62 + 61 = 0;
  μ(atom) = −1, μ(cc) = 1 proved. The perfect-difference property is proved in the kernel (`diffMask_eq` +
  `diff_surj` + the counting step `diff_inj`), and from it 62 points per line, 62 lines per point, one line per pair.
- New counting step, checked on paper: the crossing lemma (`PTree.crossing 146`, including the `−` case) gives a `+`
  node `T = A ⊔ B`, all three admissible (every tree node is, by Lemma 5.1/6.1), `|B| ≤ |A| ≤ 145 < 146 ≤ |A|+|B|`.
  Per line `α ≥ [x≥2]` (A admissible), `β ≥ [y≥2]` (B admissible), `α+β ≥ [x=y=1]` (T admissible, trace 2); the
  template's left side is `≤ (z₁+z₃)α + (z₂+z₃)β` because `f ≤ α+β` and `z ≥ 0`; `Σα ≤ 12|A|` since each point has
  at most 12 marking lines. `Σx = 62|A|`, `Σx(x−1) = |A|(|A|−1)` (ordered pairs of `A`, one line each) and
  `Σxy = |A||B|` (pairs in `A × B` are distinct points since `A ∩ B = ∅`, one line each); `Σ1 = 3783`. Summing gives
  exactly `Tmpl.total ≤ Tmpl.budget`. Lean's `key` states and proves this; `x + y ≤ 62` comes from `trace_add_le`.
- Own checker `audit/nci_pg_check.py` (stdlib, written without `pg.py`; reads `Dl` and `tmpls` from the Lean files):
  `Dl` is a perfect difference set mod 3783; every point is marked by exactly 12 lines; 61 pairs, 238,331 elements;
  moment identities on random disjoint `A, B`; the four templates hold on all `x + y ≤ 62`; all 5,329 pairs
  `b ≤ a ≤ 145`, `a + b ≥ 146` are excluded (per template 2551/3668/3241/975). Brute-force cyclic `PG(2,q)` lattices
  for `q = 3, 5, 7` (same drop-pairs rule): partial order, all meets, μ(atom) = −1, μ(cc) = 1, μ(bb) = 0, every
  element but ⊤ a meet of atoms. Mutating one template coefficient or one entry of `Dl` makes it fail.
- Trust: `lake build Lab` succeeds; `check_axioms.sh` passes (`not_NCIConjecture`, `no_winning_plane_tree`,
  `E.card_eq`: propext, Classical.choice, Quot.sound only); `check_no_sorry.sh` passes; `lake env leanchecker` on
  `Lab.NCI.PG.Plane`, `.Count`, `.Lattice` exits 0. No sorry/admit/axiom/native_decide/implemented_by; the finite
  checks use `decide +kernel` (kernel reduction, no extra axiom). Unused-tactic linter warnings in `le_trans` are
  cosmetic.
- Hygiene clean (no emails, private links or budgets in the new files).
- Notes (wording only, not affecting the proof):
  1. `ACHIEVEMENTS.md` (2026-11-28 evening entry, lines 437–443) says "counterexample to the Non-Cancelling Intersections
     conjecture ... fully Lean-checked" without "in Wilhelm's lattice form", which the NCI-3 audit required for the
     earlier entry; the set-family link (Remark 3.4, every element a meet of atoms) is again not in Lean. Suggest adding
     the qualifier. "Appears to be the smallest known explicit counterexample" is suitably hedged.
  2. The lattice is a variant of Wilhelm's: projective instead of affine plane, `w = 12` (Wilhelm's `⌈√(2q)⌉+1` would be
     13) and 61 of the 66 pairs. `PG/Lattice.lean` and the ledger row say this in substance; "Wilhelm's lattice ...
     over PG(2,61)" in the claim is acceptable but "a variant of Wilhelm's lattice" would be more exact.
  3. `explorer/nci/README.md:120` "so `238,331` is where this method stops": supported only by the floating-point LP
     closure at `q = 59`, `d = 12` (`pg_lp.py`); suggest "the method fails at `q = 59`" (as the ledger says).
  4. `ledger/nci.md:73` "Next steps: a Lean formalization looks feasible ..." is stale (pre-existing, since NCI-3).
  5. `ledger/nci.md:32` still says "audit pending"; update to "internal audit pass with notes".

## 2026-11-29 · Claim ALON-1 (Lean: Alon's graph coupon-collector conjecture is false, via cc(C₄ ⊔ C₅) > cc(3K₃)) · **pass with notes**

In-house Auditor (independent subagent).
- Statement: `OpenProblemsLab.AlonCoupon.not_alonConjecture : ¬ AlonConjecture` (`Lab/AlonCoupon/Basic.lean`).
  `cc` is defined by first-step analysis, not on a probability space. From covered set `S ≠ V`, the chain stays
  put with probability `1 − |A(S)|/n` and moves to `S ∪ {u}` with probability `1/(n·|N(v)\S|)` for each
  `v ∈ A(S)`, `u ∈ N(v)\S`. Dividing out the self-loop gives exactly `step`'s `(n + ΣΣ E(S∪u)/|N(v)\S|)/|A(S)|`,
  `E(V) = 0`. Whether the sampled vertex is itself covered is ignored, as in the paper. Each call is on a
  strictly larger set, so the fixed point is unique and equals the expected absorption time; `ccFrom k S` is exact
  for `k ≥ n − |S|`, so `cc G = ccFrom G n ∅` is exact. With an isolated vertex (e.g. `d = 0`) the true value is
  ∞ but Lean's division by 0 makes `cc` = 0; `AlonConjecture`'s `1 ≤ d` excludes this, since a `d ≥ 1` regular
  graph has `A(S) ≠ ∅` for `S ≠ V`. Alon [2] already takes `d, n` positive, so the Lean statement is equivalent
  (the extra `n = 0` case is trivial). `cliqueUnion 9 2` has blocks {0,1,2},{3,4,5},{6,7,8} = 3K₃; `C45` has
  edges 0-1-2-3-0 and 4-5-6-7-8-4, and `C45_regular` (degree 2) is checked by the kernel. Defining `cc` by the
  recursion is an acceptable, standard formalization, and it is disclosed in `Basic.lean` and the ledger.
- Proof: `ccFrom_eq_of_fixed` (induction on `k`; base case `S = univ` from the card bound; successor case
  unfolds `step` and uses `card (insert u S) = card S + 1` for `u ∉ S`) is correct. Two 512-entry tables are
  checked by the kernel to be fixed points of `step`, split 8 ways on vertices 0, 1, 2 (`by_cases`,
  exhaustive). `cc_eq_of_fixed` reads off entry 0; the final step is `norm_num` on
  1083500084269/67212633600 ≤ 11167019/705600.
- Own computation (separate DP, self-loop kept, not divided out): cc(3K₃) = 11167019/705600 ≈ 15.826 and
  cc(C₄ ⊔ C₅) = 1083500084269/67212633600 ≈ 16.120 (difference ≈ 0.294); all 512 entries of both Lean tables
  match. The paper gives no numbers for (21), but the same recursion reproduces its (24)
  cc(3C₄) = 390968681/16200000 and (25) cc(4K₃) = 222738867019/9685021500 exactly, confirming the convention.
  `audit/alon_coupon_check.py` (full chain `(I − P)E = 1` plus Monte Carlo) passes.
- Trust: `lake build Lab.AlonCoupon.Main` and `lake build Lab` succeed; `lake env leanchecker` on
  `Lab.AlonCoupon.Basic`, `.C45`, `.K3`, `.Main`, one at a time, exits 0; `#print axioms` (scratch file outside
  the repo) for `not_alonConjecture`, `cc_C45`, `cc_3K3`, `C45_regular`: propext, Classical.choice, Quot.sound
  only; `check_axioms.sh` and `check_no_sorry.sh` pass. No sorry/admit/axiom/native_decide/unsafe/implemented_by.
- Source: Deng–Wang arXiv:2611.11345v1, eq. (21). Reference [2] is N. Alon, "Problems and results in extremal
  combinatorics—II", Discrete Math. 308 (2008), 4460–4472, Section 6, Remark 3, which matches `Basic.lean`.
- Novelty: AFTD has only the follow-up open problems OP-1376/OP-1377 (source 2611.11345) and the
  AFTD-proposed OP-1437, not the conjecture. No coupon-collector content in Mathlib or formal_conjectures; no
  relevant Lean code found on GitHub. This appears to be the first formal proof.
- Hygiene clean (no claude.ai links, emails, model names or private material in the new files).
- Fixes (applied): claim status updated; the Known-results row now says "all but at most six vertices in C₄
  components"; ledger cites Alon, Discrete Math. 308 (2008); claim row says `cc` is the first-step recursion;
  `cc` docstring notes the junk value with isolated vertices.

## 2026-11-29 · Claim HC-5 (Lean: the Hessian conjecture fails in five variables, via the Meng–Yang polynomial Ψ) · **pass with notes**

In-house Auditor (independent subagent).
- Statement: `OpenProblemsLab.Hessian.not_hessianConjectureDim_five : ¬ HessianConjectureDim 5` and
  `not_hessianConjecture` (`Lab/Hessian/Main.lean`). `HessianConjectureDim n`: for every `φ ∈ ℚ[X₀,…,X_{n−1}]`, if
  `det (hess φ) = C c` with `c ≠ 0`, then `gradMap φ` is injective on `ℚⁿ`. `hess φ i j = pderiv i (pderiv j φ)` and
  `gradMap φ x i = eval x (pderiv i φ)` are the honest Mathlib notions, so there is no junk value; the Hessian
  determinant is an identity of polynomials. The paper's HC_n (Conj. 2.1) asks that the formal Legendre transform
  `φ^L` be a polynomial; its Lemma 2.4 (`φ^L` polynomial ⇒ `∇φ^L` is a global inverse of `∇φ` ⇒ `∇φ` injective) shows
  HC_n over ℚ implies `HessianConjectureDim n`, so `¬ HessianConjectureDim 5` refutes HC_5, exactly as the paper
  argues. The hypothesis is not vacuous (Ψ satisfies it).
- Fidelity to 2607.22198v2, §6 / Thm 6.1: variables `(x₁,x₂,y₁,y₂,y₃) = X 0..X 4`; `F1 = (u³, 3x₁u², −x₁³)`,
  `u = 1 + x₁x₂`; `F0` is the paper's `B` coefficients expanded (checked by hand); `Psi = A² + 13A + 2B`;
  `Pplus/Pminus = (±1, ∓3/2, 0,0,0)`; `det Hess Ψ = 128`; common gradient `(0,0,−1/2,0,0)`. All match.
- Proof: `key_det` is an abstract 5×5 identity over any commutative ring (cofactor expansion and `ring`). `hess_eq`
  checks all 25 entries of `hess Psi` against the block form (upper-left block is `hess Psi` itself, legitimate since
  `key_det` does not depend on it). `det_q` reduces to `jac` (Alpöge's Jacobian `−2` at `x₃ = A + 13/2`).
  `det_hess_Psi` is `32·(−2)·(−2) = 128`; `grad_collision` evaluates the gradient directly. This direct block
  computation differs slightly from the paper's bordered-matrix argument and is correct.
- Own check: `python3 -I audit/hessian_check.py` passes (about 2.5 min): degree 14, 42 monomials, integer
  coefficients, Alpöge's Jacobian `−2`, the full symbolic 5×5 Hessian determinant (Berkowitz, no block identity)
  equals 128, and both gradients are `[0,0,−1/2,0,0]`.
- Trust: `lake build Lab.Hessian.Main` succeeds (about 21 s); `lake env leanchecker Lab.Hessian.Main` exits 0;
  `#print axioms` (scratch file outside the repo) for `not_hessianConjecture`, `not_hessianConjectureDim_five`,
  `det_hess_Psi`, `grad_collision`: propext, Classical.choice, Quot.sound only; `check_axioms.sh` (after
  `lake build Lab`) and `check_no_sorry.sh` pass. No sorry/admit/axiom/native_decide/unsafe/implemented_by.
- Novelty: nothing in AFTD; the paper's verification is a hand proof plus SymPy scripts
  (github.com/malyang/hc5-counterexample). No Lean or other proof-assistant formalization of HC_5 found, and
  formal_conjectures has no Hessian conjecture. Alpöge's JC_3 map is already formalized (Isabelle AFP
  `Jacobian_Counterexample`), but the Hessian counterexample appears to be new to formal verification.
- Hygiene clean (no claude.ai links, emails, model names or private material in the new files).
- Notes (applied): module doc now says the paper's proof is by hand with SymPy scripts; the `HessianConjectureDim`
  docstring names the Legendre form and Lemma 2.4; ledger status says "HC_5 refuted (formalized); HC_4 open"; the
  `n ≤ 3` attribution is split (`n = 1` classical, `n = 2, 3` de Bondt); the JC_3 row notes the Isabelle AFP
  formalization; claim status updated.

## 2026-11-29 · open-problems-lab PR #141 (Happy Edge Conjecture notes, `explorer/happy-edge/`) · **pass with notes**
- Notes only, no claim. Reviewed `flip.cpp`: flip move, mode 1 (common edges never removed), admissible bound (missing target edges) and transposition table are sound; `flipb` resets state per instance.
- Reproduced: `inst30.py` trees are plane spanning trees (13 common, 16 missing); d = 19 (none at 16–18); with happy edges kept, none up to 19 (62.4M nodes); replayed a 19-flip path step by step.
- Reproduced `g6.py 5` (249 gadgets, 0 compatible) and `g6.py 6` (11,709, 0 compatible); the compatibility test detects `G7`.
- Wording is evidence only; hygiene clean.
- Notes (applied): document the 3-parking budget in gadget enumeration; say that `path.py` uses the `mix.py` labelling; point to the helper scripts.

---

## 2026-11-28 · open-problems-lab PR #64 (team workflow: `WORKFLOW.md`, chunk template, sharded searches `explorer/unstable-asymmetric/shard.py`, `explorer/petersen-colouring/shard5.py`) · **pass, conditional on green CI**

Internal audit, outside review welcome. Reviewed at 22fbc79. No Lean changes.

- **Filters:** `shard.py` applies the same chain as `ext.py` (non-bipartite, vertex-determining, asymmetric, unstable iff |Aut(G×K₂)| > 2|Aut G|, odd-k cycle-pair test); connectivity comes from `geng -c`. `shard5.py` applies the same S test, all 120 dangling orders and the same hub bridgelessness stand-in as `rand5.py`; poles with no P-colouring are now reported as hits (conservative).
- **Independent runs:** both self-tests pass in a clean worktree (|S| = 1740, |Col F| = 1380, disjoint); k = 5 and k = 7 logs regenerated from the networkx atlas match (4 and 22 five-poles, no hit); n = 9..11 connected-graph totals match OEIS A001349.
- **Scope:** README correctly says empty Petersen results rule out only the one-F-replacement family and do not raise the general lower bound of 40; hits need `verify.py`.
- **Privacy:** nothing private in WORKFLOW.md, the template or README edits.
- **Nits:** optional `is_connected` guard in `shard.py`; the Auditor will rerun about 1 in 10 shards and every hit as WORKFLOW.md says.

---

## 2026-11-28 · open-problems-lab PR #81 (Erdős #757 idea-seat pass: `explorer/erdos757/IDEAS.md`, gluing tests, `gadgets/ord_pair.py`) · **pass with notes**

Internal audit, outside review welcome. Reviewed at fff886c. No Lean changes; no new bound on c is claimed.

- **17τ ≤ 8n − 8 (n ≥ 4), f(20) = 12, f(22) = 13, nothing below 5/9 under 29 points:** correct. From `theorem6` (17τ ≤ 4n_H + 4m + i) and m ≤ n − 2; isolated progressions handled by deleting them (17τ ≤ 8n − 8 − 7i when n − 3i ≥ 2, small cases direct). Upper bounds from separated unions, e.g. f(14) + f(3) + f(3) and f(10) + f(12). First admissible sizes below 5/9: (29,16), (31,17), (33,18), (35,19), each needing m = n − 2 (own enumeration).
- **Conjectures A and B:** labelled as conjectures; tightness, thresholds, c ≥ 6/11 under B, first open cells (A-violators allowed by Henning–Yeo up to n = 27; next (28,23,12)), (25,23,11) as the first A/B disagreement, 47 points under B, smallest chain periods (11,5), (20,9): all confirmed by own enumeration.
- **Gluing tests:** `glue_edge.py` rerun (15,840 gluings, none with τ ≥ 11; the abstract test covers every embedding of the ten block types). `glue23.py` logic checked, not rerun; it is a sample.
- **`ord_pair.py`:** certificate telescopes correctly, encoding checked, self-test rerun (FOUND (11,11,10) = 5/9, PASS).
- **Notes:** (1) spell out the isolated-progression step and name the unions used for f(20), f(22); (2) "Conjecture A is a theorem for n ≤ 17" → "holds for n ≤ 17, given Salavatov's (unaudited, external) computation"; (3) mention component additivity for the isolated-progression term in the n ≤ 15 step; (4) card 3: the targets are the smallest periods reachable by two-gadget alternation, not the smallest B allows (p = 11); (5) `glue23.py` dedupes by WL hash, so say "one representative per WL-hash class (39,758 classes)".

## 2026-11-28 · open-problems-lab PR #88 (helper queue results: Mizzi n = 10 shards, Petersen five-pole chunks) · **pass**

- **Mizzi asymmetric unstable graphs, n = 10:** the four shard logs add up to 11,716,571 asymmetric connected graphs. I reran shard 1/4 independently with nauty CLI tools and my own canonical-double-cover builder (`geng -cq 10 1/4 | pickg -a1`, build G×K₂, `countg --a`): 1,747,187 asymmetric connected graphs, 150 bipartite (excluded), 1,747,037 candidates, every |Aut(G×K₂)| = 2, so 0 unstable. This matches the log. The checker was first validated on C6 plus a pendant vertex (group 16) and on Petersen (240).
- **Petersen colouring five-poles:** reran k = 9 (166/166/163) and k = 11 (1492/1492/1457), no hits, both identical to the logs. The geng k = 5 and 7 logs match the earlier atlas logs.
- **Note:** the scripts (`shard5.py` etc.) come from PR #64. Merge PR #64 first so the results can be reproduced from main.

## 2026-11-29 · open-problems-lab PR #80 (Mizzi n = 9 validation log, outside helper RocketSloth, chunk #68) · **pass**

- **Counts:** independent rerun with nauty CLI tools and my own canonical-double-cover builder: `geng -cq 9` gives 261,080 connected graphs (OEIS A001349(9), = `graphs_read`); 131,452 asymmetric (OEIS A124059(9)); 74 bipartite excluded, 131,378 candidates (= `asymmetric_candidates`); every |Aut(G×K₂)| = 2, so 0 unstable (= log). Agrees with the earlier `ext.py` n = 9 result (0).
- **Note:** the script that wrote the log (`shard.py`) comes from PR #64. Merge PR #64 first.

## 2026-11-29 · open-problems-lab PR #90 (Petersen k = 13 shard logs, chunks #76/#77; ledger rows: Mizzi needs ≥ 11 vertices, 5-pole family empty on ≤ 48 vertices) · **pass**

- **Counts:** `geng -cq -D3 13 17:17 r/4` gives 3,306 / 5,626 / 3,608 / 3,233 (total 15,773), identical to each log's `graphs_read` and `five_poles`.
- **Rerun:** shard 3/4 reran with `shard5.py`: 3,233 / 3,233 / 3,148, no hits, identical to the log.
- **Ledger rows:** pole counts 4, 22, 166, 1,492, 15,773 match the audited logs; 35 + k ≤ 48 for k ≤ 13; the scope caveat is correct. Mizzi n = 10 rests on the PR #88 audit (11,716,571 = OEIS A001349(10)).

## 2026-11-29 · open-problems-lab PR #100 (QUEUE.md next batch, docs only) · **pass**

- Issue links #83–#86, #91, #92–#99 match their issues. Commands are correct (k = 15 uses 20 edges; the n = 11 total 1,006,700,565 = OEIS A001349(11)). The "done so far, no hits" line matches audited results.

## 2026-11-29 · open-problems-lab PR #102 (Erdős #757 slack search n = 20 and 23, seed 1, outside helper RocketSloth, chunk #86) · **pass**

- **Reproduced:** a full rerun of n = 20 seed 1 is identical line for line (except seconds); the self-test passes; the logs come from `anneal_slack 1` (PR #81).
- **Checked:** slackA/slackB arithmetic holds on every row, all ≥ 0 (best slackA 2 / 3, slackB 0 / 0). For the best sets, τ = 8 and 9 by my own MaxSAT. Claims: n = 23 was claimed by RocketSloth only, so there's no double count. Heuristic evidence only, not a proof.
- **Update (head 7059456):** adds n = 24 (arithmetic holds, all slack values ≥ 0, best slackA 5 / slackB 1, MaxSAT τ = 9) and the (12, 12) chain shard 1/8, whose log was recovered from `/proc/<pid>/fd/1`. The recovered log has exactly the 512 expected pairs in order. I reran all 512 pairs independently (fresh conflicts, CaDiCaL): 512 UNSAT. The log is accepted. Pass at this head.
- **Update (head bd6d2e8):** adds n = 25 (RocketSloth's claim only; arithmetic holds, all slack values ≥ 0, best slackA 6 / slackB 0, m = 12, MaxSAT τ = 9). Pass at this head.

## 2026-11-29 · open-problems-lab PR #112 (QUEUE.md: Mizzi n = 11 shards 8–15, issues #104–#111, docs only) · **pass**

- Issues #104–#111 follow the #92 command pattern with the correct shard/res/mod/log names, and the queue rows link correctly. The done line ("Petersen k = 5 to 13") is correct with PR #90 on main.

## 2026-11-29 · open-problems-lab PR #114 (Mizzi n = 11, shards 0–3 of 32, chunks #92–#95) · **pass**

- `geng -cu 11 r/32` counts match every shard's `graphs_read` (total 123,869,439). I reran shard 2 independently with nauty CLI tools and my own CDC builder: 21,843,500 asymmetric, 95 bipartite, 21,843,405 candidates (= log), all |Aut(G×K₂)| = 2, 0 unstable. 4 of 32 shards are done.

## 2026-11-29 · open-problems-lab PR #115 (Erdős #757 chains (12, 12) shard 0/8, chunk #83; slack annealing n = 18, 19, 21, 22, chunk #86) · **pass**

- The chain log has exactly the 512 expected pairs (`pairs[0::8]`) in order, all UNSAT. I reran 8 sampled pairs from scratch (fresh conflicts, CaDiCaL): all UNSAT.
- In the annealing logs, the slack arithmetic holds on every row and all values are ≥ 0. Minimum slackA / slackB: 3/1, 4/0, 4/1, 5/0. For the best sets, τ = 7, 7, 8, 8 by my own MaxSAT. Heuristic evidence only.

## 2026-11-29 · open-problems-lab PR #116 (Petersen k = 15, shard 0/24, chunk #91) · **pass**

- `geng -cu -D3 15 20:20 0/24` gives 2,439 (= log). A full rerun with `shard5.py` (split three ways) gave 2,439 / 2,439 / 2,384 with no hits, identical to the log.

## 2026-11-29 · open-problems-lab PR #140 (QUEUE.md: Petersen k = 15 shards 1–23, issues #117–#139, docs only) · **pass** (after fixes)

- Issue numbers (#116 + K) and commands match #91, and the #86 claims are correct. The first version said "about 45 minutes each", but geng shard sizes range from 937 to 24,749 poles (193,699 in total; shard 6 about 7.5 h). Fixed: each issue now gives its own pole count and estimate. #83 moved to done.

## 2026-11-29 · open-problems-lab PR #142 (Erdős #757 chains (11, 13), timing shard 0/128, chunk #85) · **pass**

- The log has exactly the 62 expected pairs (`pairs[0::128]` of 7,920; #85's "77" was off), all UNSAT, no timeouts (max 714 s of 900). I reran 6 sampled pairs from scratch (fresh conflicts, CaDiCaL): all UNSAT. About 5.3 min per pair, so the full (11, 13) search is about 700 CPU-hours.

## 2026-11-29 · open-problems-lab PR #143 (Erdős #757 chains: mirror-symmetry reduction `gadgets/pair_filter.py`, `ord_pair.py --pairs`) · **pass at v2** (v1 changed)

- **v1 issue:** besides the valid maps (swap pa, r pb) and (r pa, swap pb), it used (r pa, r pb), justified as "reflecting the line". The real whole-line reflection is (r∘swap, r∘swap), the composition of the two valid maps. (r, r) row-permutes both transfer tables by 01↔10 and has no proof. v2 drops it.
- **Checked:** the two valid maps give literally the same point set (B ↦ mirror B). Exhaustive small cases with mixed answers, (8,8,7), plus (8,8,6), (8,9,7), (9,8,7), (9,9,7), (9,9,8), (9,10,8) and (10,10,8), show zero disagreements within orbits. The v2 lists have 1,938 open orbits for (11,13,11) and 306 for (12,12,11), matching my recount. The representatives are distinct and unsolved, and together with the solved orbits they cover all pairs.
- **Note:** for nA = nB the A↔B swap (from PR #81) is exact for the cycle mean; the PM-capped encoding is only symmetric up to a potential shift.

## 2026-11-29 · open-problems-lab PR #145 (QUEUE.md + issue #144: remaining (12, 12, 11) orbits via `ord_pair.py --pairs`, docs only) · **pass**

- The #144 command parses correctly against the merged code: time limit 0 means CaDiCaL with no limit, `[K::4]` slices cover the representative list, and PM = 6. The orbit-log names and their `"PM": 6` SUMMARY lines are picked up by `pair_filter.py`. The 306-orbit list is complete without #84 shard 2. The self-test strings match.

## 2026-11-29 · Claim PP-1 (Lean: four colours need five monochromatic paths on every K_n, n ≥ 64; open-problems-lab PR #161) · **pass with notes**
- Statement `four_colours_five_paths` is faithful: a symmetric colouring of `Fin n` with no 4 (possibly empty) `Nodup` monochromatic lists covering every vertex exactly once. Allowing empty lists and freely coloured singletons is exactly "no partition into ≤ 4 monochromatic paths". The diagonal of the colouring is irrelevant because of `Nodup`.
- No sorry, native_decide or extra axioms. `#print axioms` gives propext, Classical.choice and Quot.sound. `lake build` passes and `leanchecker` passes (55 s). Peak elaboration RSS is about 7.9 GB.
- The Farkas soundness argument (`check_sound`) is correct. `certs_fst = comps 13 4` covers all 1,820 type patterns.
- Independent check (own script): the Lean data tables match the `AG(2,3)` base and the stated sizes and inside colours. Our own per-path ILP/LP is infeasible for n = 64, 65, 66 and 67. The control with 63 vertices (one vertex of H removed) is feasible.
- Notes (applied): ledger status updated; README says the sufficiency direction is brute-force evidence only and is not used by Lean. Not checked against the paper: Liu–Wu's own sizes for n ≥ 118.

## 2026-11-29 · open-problems-lab PR #147 (Erdős #757 slack annealing n = 26, 27; chains (12, 12) shard 2/8; outside helper RocketSloth) · **pass**

- The chain log has exactly the 512 expected pairs (`pairs[2::8]`), all UNSAT. I reran 8 sampled pairs from scratch (fresh conflicts, CaDiCaL): all UNSAT. In the annealing logs the arithmetic holds and all slack values are ≥ 0 (minimum 5/2 and 6/1). For the best sets, τ = 10 and 10 by my own MaxSAT. Claims are clean.

## 2026-11-29 · open-problems-lab PRs #148, #149 (Mizzi n = 11, shards 12–15 and 4–7 of 32) · **pass**

- `geng -cu` counts match all eight shards (#149 total 133,665,852). Independent reruns with nauty CLI tools and my own CDC builder: shard 12 gave 21,023,356 candidates, shard 4 gave 22,071,943, both equal to the logs, with 0 unstable. 12 of 32 shards are done.

## 2026-11-29 · open-problems-lab PR #158 (QUEUE.md: Mizzi n = 11 shards 16–23, issues #150–#157, docs only) · **pass**

- Shard K = issue #134 + K; the #92 command pattern was spot-checked on #150, #154 and #157. Petersen k = 15 shard 0 is correctly moved to done.

## 2026-11-29 · open-problems-lab PR #160 (Mizzi n = 11, shards 8–11 of 32, merged from 16 sub-runs each) · **pass**

- The sub-logs sum exactly to the merged logs. Sub-run j takes the 1-based geng lines ≡ j (mod 16), and all 64 per-sub counts match geng, so the 16 sub-runs partition each shard. Shard totals equal `geng -cu`. My independent rerun of the whole of shard 9 (nauty CLI tools plus my own CDC builder) gave 21,861,742 candidates (= log) and 0 unstable. 16 of 32 shards are done.

## 2026-11-29 · open-problems-lab PR #163 (Erdős #757 chains (12, 12, 11): the 306 remaining orbits, chunk #144) · **pass**

- The orbit logs hold exactly the 306 `pair_filter.py` representatives, all UNSAT (no time limit, PM = 6). In my own coverage check, the UNSAT pairs from the PM = 6 logs (shards 0–1 of 8 plus the orbit logs, pilots excluded) cover all 8,100 port pairs under the audited group. I reran 8 sampled representatives from scratch (CaDiCaL): all UNSAT. Result: there is no (12, 12) two-gadget chain with growth 11/20 within the `ord_pair.py` model (potentials ≤ PM = 6, A↔B swap for nA = nB).

## 2026-11-29 · open-problems-lab PR #164 (Petersen k = 15 shards 12, 13, 15, 16, 17, 19 of 24; Erdős #757 slack annealing n = 28–30) · **pass**

- All six shard sizes equal `geng -cu` (2,358 / 1,040 / 2,386 / 937 / 1,173 / 2,981). My full reruns of shards 13 and 16 are identical to the logs (1,040/1,027 and 937/909 tested), with no hits.
- Annealing: the slack arithmetic holds on every row and all values are ≥ 0 (minimum slackB 0, 0, 1). For the best sets, τ = 10, 11, 11 by my own MaxSAT. I reran rep 0 at n = 28 and n = 30, and both reproduce the logged rows exactly.

## 2026-11-29 · open-problems-lab PR #165 (Petersen k = 15 shard 9 of 24, merged from 16 sub-runs) · **pass**

- The 16 sub-logs sum to the merged log: 11,177 read (= `geng -cu`), 10,843 tested, no hits. The per-sub counts match the 1-based NR mod 16 split of the geng stream, so the sub-runs partition the shard. My independent rerun of sub-run 0 gave 698/680, identical to the sub-log, with no hits.

## 2026-11-29 · open-problems-lab PR #167 (Petersen k = 15 shards 14, 18, 22, 23 of 24) · **pass**

- All four shard sizes equal `geng -cu` (3,221 / 4,505 / 4,065 / 6,259, 18,050 in total). My full independent rerun of shard 14 (geng stream split four ways) gave 3,221 read and 3,141 tested, with no hits, identical to the log.

## 2026-11-29 · PR #207 (Alon coupon-collector d = 2: extremal union-of-cycles search, `explorer/alon-coupon/`, log n = 9–13, QUEUE row 4; no Lean) · **pass with notes**

In-house Auditor (independent subagent).
- `cc()` in `search.py` is the same first-step recursion as `step`/`ccFrom` in `Lab/AlonCoupon/Basic.lean` (|A(S)| > 0
  for S ≠ V since there are no isolated vertices); the descending mask order is valid (every successor `S | 1<<u` is
  numerically larger); cycle neighbours (i ± 1 mod p) are correct including 3-cycles (`[3,3,3]` from cycles equals 3K3
  from edges); partitions into parts ≥ 3 are non-decreasing with no duplicates (counts 4/5/6/9/10 for n = 9–13).
- `--selftest` passes; an independent dense Markov-chain solve (self-loops kept) matches all four expected fractions
  (3K3, C4+C5, 3C4, 4K3) to within 2e-14, and a Monte Carlo run agrees within its standard error.
- Rerunning n = 9–13 reproduces `logs/n09-13.json` exactly apart from `seconds`; the README table and its exact ties
  match the log.
- Notes (applied): README cost corrected to 2.7–3× per step (measured n = 16/17/18/19: 6/18/48/129 s; n = 22 about
  45–60 min); README says ties for n ≥ 15 are float-precision only. QUEUE row 4 estimates hold. Hygiene clean.

## 2026-11-29 · Claim GMM-1 (Lean: the Gravier–Maffray–Mohar clique-partition conjecture f(G) = w(G) is false for G₅,₄ = C₅[K₄]; arXiv:2611.07924 Thm 1.3) · **pass with notes**

In-house Auditor (independent subagent).
- Statement is faithful to 2611.07924 §1: `Admissible` = L_m(G) (exact size m, disjoint at distinct non-adjacent
  vertices), `colourSets`/`ncard` = C_G(L)/N_L, `fPrime` = f', `w` = min ∏ C(m,|Q|) over `Finpartition`s into cliques;
  `CliquePartitionConjecture` (∀ n, G on `Fin n`, f'(G,n) = w(G,n)) is GMM Conj. 1 via their Lemma 1 (= paper
  Lemma 2.1; exact-size lists give the same minimum). Colours in ℕ as in the paper. No junk values: at m = n the
  admissible set is non-empty and every `colourSets` is finite (inside the union of the lists) and non-empty, and
  `w`'s set contains `⊥`; the proof only uses `sInf ≤` at the genuine `L54` and `le_csInf`. `G54` is C₅[K₄]; `L54` is
  the paper's Lemma 3.1 construction (t = 4, m = 20).
- `lake env lean -DautoImplicit=false` exits 0 (about 26 s). `#print axioms not_cliquePartitionConjecture` (also
  `fPrime_le`, `w_ge`): propext, Classical.choice, Quot.sound. No sorry, admit, axiom, native_decide, unsafe or
  implemented_by.
- Own DP confirms `minProd` is exactly the least ∏ C(20,s) (1 ≤ s ≤ 8) for every r ≤ 20; soundness needs only
  `minProd_step` and r = 20.
- `audit/clique_partition_check.py` reproduces (about 3 min): 1,200 cliques, max size 8, w(G₅,₄, 20) =
  76,882,596,160,500 = C(20,8)² C(20,4) exactly, > C(50,20) = 47,129,212,243,960. It is independent of the Lean
  route (explicit clique list plus exhaustive partition search); smallest-uncovered-vertex branching lists each
  partition once, and pruning is valid since all factors are ≥ 1.
- Novelty: AFTD (kb 2026-11-27) cites 2611.07924 only for the definitions and Thm 6.1 (f(G) = n² iff Gᶜ is a star),
  all stated and unproved; nothing on Thm 1.3, w, the GMM/Wu–Zhang conjectures or G₅,₄. No formalization found on the
  web. Hygiene clean.
- Notes (applied): shortlist row 19 and the ledger now say AFTD lists the paper's definitions and Thm 6.1 only; the
  module docstring says Lean proves `≤ w`, with equality from the paper and the script; unused binders and the unused
  `DecidableRel` binder removed; docstring notes only `m = n` is used.

## 2026-11-29 · Claim LOV-1 (Lean: Lovász's 1975 matching-reduction conjecture is false for r = 3; line hypergraph of GP(11, 2); arXiv:2506.21286, first disproof arXiv:2505.05339) · **pass with notes**

In-house Auditor (independent subagent).
- Statement is faithful to Clow–Haxell–Mohar 2505.05339 Conj. 1.2 (= AGPS 2506.21286 Conj. 1). `IsPartiteUniform 3 E`
  (some `f : Fin m → Fin 3` with `e.card = 3` and `e.image f = univ`) is "3-partite 3-uniform"; `matchingNumber` is the
  sup of `card` over pairwise-disjoint subfamilies (finite, no junk value); `deleteVerts` keeps exactly the edges missing
  `S`; `LovaszConjecture3` asks for `S.card ≤ 2`, weaker than "exactly 2", so its negation is at least as strong as
  refuting the conjecture; `E.Nonempty` is the "at least one edge" hypothesis. `ge` is Definition 8 of 2506.21286
  (n = 11, k = 2); `star`/`L` are the incidence sets and the line hypergraph; `col` is a proper Tait colouring.
  Soundness does not depend on `L` being GP(11, 2): every step is proved about the concrete `L`.
- `lake env lean -DautoImplicit=false` exits 0 (about 41 s); `#print axioms not_lovaszConjecture3` (scratch file
  outside the repo): propext, Classical.choice, Quot.sound; `lake build Lab.LovaszRyser.Main` succeeds and
  `lake env leanchecker Lab.LovaszRyser.Main` exits 0. No sorry, admit, axiom, native_decide, unsafe or
  implemented_by; only `decide +kernel`.
- Proof route checked: α ≤ 8 by double counting (each vertex in 5 of 11 five-rung segments; each segment is the `pv`
  image of a 10-vertex pattern with α ≤ 4, a Bool check over 1024 cases; 5α ≤ 44); a matching of stars gives an
  independent set of centres; 71 independent 8-sets cover all 33 × 33 edge pairs including i = j; the reduction from
  `S` to `{i, j}` covers |S| = 0, 1, 2 and the monotonicity step is correct.
- `audit/lovasz_check.py` passes (0.3 s) and is independent of `cands`, `seg`, `pv`, `col`: rebuilds GP(11, 2), finds a
  3-edge-colouring, computes α = 8 and the minimum over edge pairs of α(G − endpoints) = 8 by branch and bound, and
  checks star-disjointness ⇔ non-adjacency.
- Novelty: AFTD has nothing on 2505.05339, 2506.21286 or the Lovász/Ryser matching conjecture; no Lean formalization
  of this conjecture or a counterexample to it found. openai/math formalizes a separate claimed counterexample to
  Ryser's conjecture for very large r, which says nothing about r = 3. Hygiene clean.
- Notes (applied): ledger says Ryser is open for small r ≥ 4 with a 2026 preprint claiming counterexamples for very
  large r; F168D and the Combinatorica reference added; script docstring item 4 reworded; two unused simp arguments
  removed; shortlist novelty cell mentions the separate Ryser formalization.

## 2026-11-29 · open-problems-lab PR #169 (`ord_pair.py --log` resumable mode for the (11, 13, 11) orbit chunks) · **pass at v2** (v1 changed)

- v1 did not tie a log to its parameters, so a reused log could report a false "all UNSAT". v2 (55c8c3c) writes a
  `PARAMS` header (sizes, PM, time limit, shard, pairs file, slice length and slice hash) and refuses to resume a log
  whose header differs. Checked by resuming with matching and mismatching parameters.

## 2026-11-29 · Claim PP-2 (Lean: four colours need eight monochromatic paths on every K_{n,n}, n ≥ 48; open-problems-lab PR #251) · **pass**

- Statement faithful (balanced complete bipartite graph, 4-edge-colouring, partition of the vertices into
  monochromatic paths). CI replayed; `#print axioms`: propext, Classical.choice, Quot.sound only. My own `fam.py`
  recomputation of the base family gives 8.

## 2026-11-29 · open-problems-lab PR #260 (QUEUE re-rank; C37 degree-5 and Erdős #1186 helper chunks) · **pass at v2**

- v2 (599f33b) runs only the 17 prime-order symmetry types (`prime_types`); I recomputed the list of types and the
  chunk split.

## 2026-11-29 · open-problems-lab PR #263 ((11, 13, 11) orbit chunk 0, shards 0–3) · **pass**

- Headers, slice hashes and pair sets match `pairs[s::216]`; all UNSAT, missing 0. Two sampled pairs rerun UNSAT.

## 2026-11-29 · Claim 757-5 (Lean: 17τ ≤ 8n − 8; f(20) = 12, f(22) = 13; open-problems-lab PR #276) · **pass**

- Statement faithful; the 20- and 22-point witnesses (`D₀ ∪ D₁`, `U ∪ D₁`) checked by my own Python (all (4,5)
  conditions, Sidon numbers 12 and 13). Values are not new (found earlier outside); hturcotte1/Erdos-757 has no Lean,
  so ours is the first Lean proof we know of. Axioms standard.

## 2026-11-29 · open-problems-lab PR #281 (Erdős #757 Conjecture A scaffolding and smallest-counterexample lemmas, Lean) · **pass at v2**

- v2 (dfc6371): `ConjectureASet` and its hypergraph form agree; `IsMinCounter` is faithful to "smallest
  counterexample". These are reductions, not progress on Conjecture A itself.

## 2026-11-29 · open-problems-lab PR #147, later commits (7c1d180, 7d54cbf: Petersen k = 15 shards 5 and 7, Mizzi n = 11 shards 16 and 17, Alon n = 14–18) · **pass**

- k = 15 shard 5 rerun in full: 5,621 read, 5,338 tested, identical. Shard 7: size 17,260 = `geng -cu` (not rerun).
- Mizzi shards 16 and 17 rerun with my own canonical-double-cover pipeline: 20,359,389 and 25,950,562 candidates,
  all stable, identical. Alon n = 14–18 rerun with main's `search.py`: identical.

## 2026-11-29 · open-problems-lab PR #278 (QUEUE.md path-partition helper searches #264–#277; `hunt.py` k8 fix) · **pass**

## 2026-11-29 · open-problems-lab PRs #283, #262, #259 (Erdős #757 notes: perturbed Henning–Yeo weights; Conjecture A proof-attempt notes; literature pass) · **pass as notes**

- #283 v2 (3e6a1b9): derivations (I)–(IV) checked. #259: cells and slacks reproduced.

## 2026-11-29 · open-problems-lab PR #229 (Petersen k = 15 shards 1–4 of 24) · **pass**

- Sizes equal `geng -cu`; shard 4 rerun in full: 4,965 read, 4,835 tested, no hits, identical.

## 2026-11-29 · open-problems-lab PR #228 (Petersen k = 15 shards 10, 11, 20, 21; (11, 13, 11) chunks 1, 3, 6, 8) · **pass**

- Sizes equal `geng -cu`; shard 11 rerun in full: 6,196 read, 6,071 tested, no hits, identical. Chunk logs: headers,
  slice hashes, pair sets exact, all UNSAT; one sampled pair per chunk rerun UNSAT.

## 2026-11-29 · open-problems-lab PRs #279, #282, #284 ((11, 13, 11) chunks 5; 2, 4, 7; 51–53. Alon d = 2 n = 21, 22) · **pass**

- All chunk logs: headers, slice hashes and pair sets exact, all UNSAT, missing 0. Sampled pairs rerun UNSAT
  ((1,6),(3,10); (3,7),(3,6); (2,5),(9,5); (3,5),(5,4); (3,7),(2,6)). Shards 208–211 were also run independently in
  closed PR #287, with identical verdicts.
- Alon n = 21 rerun: 60 graphs (= partitions of 21 into parts ≥ 3), identical, best [4,4,4,4,5]. n = 22: 73 graphs,
  structurally consistent; top case not rerun.

## 2026-11-29 · open-problems-lab PR #285 (Mizzi n = 11, shards 18–21 of 32) · **pass**

- `graphs_read` equals `geng -cu 11 r/32` for all four; sub-logs sum to the merged logs. Independent rerun of shard 18
  sub-run 01 (`NR%16==1`) with my own double-cover pipeline: 1,312,605 candidates, all stable, identical.

## 2026-11-29 · open-problems-lab PR #297 (QUEUE.md: Mizzi n = 11 shards 24–31, issues #289–#296) · **pass**

- Issue mapping and status lines correct; the #289 resume loop (skip on final line, `.tmp` then `mv`, ≤ 4 jobs,
  `NR%16==j`) is sound. Suggested: check the 16 `graphs_read` sum against `geng -cu`, since there is no `pipefail`.

## 2026-11-29 · open-problems-lab PR #286 (Erdős #757 seat 2 notes §6–§7: pendant-H₁₀ potential, proof plan for 9001/17000) · **pass as notes** (19a4517, re-checked at a2de24f)

- Arithmetic at (A, B) = (4009, 3990): 8A + 9B − 68000 = −18, 7A + 6B = 52003 ≥ 51000, 15·7999 − 7·17000 = 985;
  δ formula 9β − 8α = 68000 − 8A − 9B = 18.
- Reran `center_nonlocal.py` (1949 exactly in the 9 degree patterns stated, −18 otherwise), `combo.py` (5013, 985),
  `combo2.py` (985, 4010), `p2_general_f.py` (6192 configurations, least drop 2970), `p2_general.py` (worst −18) and
  `p2_ident.py` seeds 0–3 × 400 (least 6960): all as stated.
- A plan, not a proof: everything is in general position (fresh outside vertices are never deleted and are never leaves),
  and Claim 4 must be re-checked with the new `HasExc`.

## 2026-11-29 · open-problems-lab PR #288 (helper logs: Erdős #757 (11, 13, 11) orbit chunk 9, shards 40 to 43 of 216, #180, RocketSloth) · **pass**

Second in-house Auditor (search logs), head b4d2e11.
- PARAMS headers match the issue (nA 11, nB 13, G 11, PM 6, tlim null, chunks-11-13-11.json, 216 shards); slice_len 9 and slice_sha recomputed from `pairs[s::216]` match for all four shards, and each log covers exactly its slice. 36/36 UNSAT, no FOUND, TIMEOUT or RESUME; SUMMARY lines agree. No overlap with logs on main.
- Fresh rerun (`ord_pair.py selftest` → SELFTEST PASS), one pair per shard: 40 ((1,4),(5,7)), 41 ((3,7),(10,1)), 42 ((2,8),(1,5)), 43 ((2,3),(11,8)), all UNSAT.
- The PR says Petersen k = 15 shards 6 and 8 (#122, #124) will be added later; those need a fresh audit before merge.

## 2026-11-29 · open-problems-lab PR #299 (shortlist: Erdős #634, 19 settled by Beeson–Roşu; #128 to rank 2) · **pass** (786fae7)

- Citation checked against arXiv:2607.23453 v4 (2026-11-10): prime N is possible only for N = 2, 3 or N ≡ 1 mod 4, so
  19 is impossible; proofs formalized in Lean; v1–v3 had retracted proofs for two shapes. Wording now limits the claim
  to primes (composite n still open), after an audit note on d98b897.

## 2026-11-29 · open-problems-lab PR #308 (Erdős #757 third route: left/right tree bounds for Conjecture A, notes) · **pass as notes** (d41e845)

- `tree_check.py selftest` passes. Both summaries rerun from freshly downloaded `hturcotte1/Erdos-757` files are identical
  to the committed logs (2,910 census rows; 19,630 step-3 rows: tree 861, cut 77, scans 1106/1131, max-degree 605/638).
- Independent script (no networkx or pysat): `edges_list` equals the set's progressions in every sampled row; leaf-stripping
  forest matching reproduces the 861 tree-bound failures. Own HiGHS LP: τ*(S_0, S_1, S_2) = 3.2, 6.138, 9.143.
- Notes: the §2 rows for K = 6, 7 and the outside record sets are not covered by the reproduce commands; "new observation"
  could be softened.

## 2026-11-29 · Claims FH-1 (Lean: the Fasi–Higham Padé positivity conjecture is false; Scardino arXiv:2610.39051 Thm 8.5) and CV-1 (Lean: Calvert–Vamanamurthy fails for quartics in three variables; Aduén arXiv:2611.02068 Thm 2.1) · **pass** (open-problems-lab PR #309, dfda412)

- FH-1: `padeDen` is (1.1) of 2610.39051; `FasiHighamConjecture` is its Conjecture 1 (all k, odd m, every coefficient
  of the ℚ⟦X⟧ inverse); `inv_mk_eq` ties the kernel recurrence to the true inverse. Own exact recurrence reproduces
  c₃₈(66,5), c₃₇(44,7), c₄₂(45,9), c₄₁(42,9) < 0 (each the first negative index). The "smaller k" claim is a finite scan (FH-2).
- CV-1: `CVProperty 3 4` (degree ≤ 4; p has exact degree 4). sympy: only critical point 0, Hessian eigenvalues 2, 3 ± √5,
  p(3, −2, −3) = −5.
- CI: both files built and replayed by leanchecker; `#print axioms`: propext, Classical.choice, Quot.sound; no
  native_decide. Audit scripts pass.

## 2026-11-29 · open-problems-lab PR #364 (RESULTS.md one-page summary, generated from results/results.toml) · **pass with one wording fix (applied)**

- Recorded from the Auditor's review on PR #364. `make_results.py` regenerates `RESULTS.md` byte-identically (65
  results); header counts correct (10 / 48 / 6 / 1; 57 Lean-checked). No private material found.
- Honesty labels checked: Erdős #1186 (others first, Marquardt), C37 degree 4 (others first, Koshta/Pinho), #757
  f(20)/f(22) (others first, hturcotte1/Salavatov), List Total every k (new, with Noel caveat), Edmonds–Johnson extras
  (new, matrices credited to Del Pia). Spot checks of 9/17, NCI, GMR, Petersen and Mizzi match their ledgers.
- Fix applied: the Ecology entry now says the cycles are for parameters near a certified weak focus, and calls tri03 a
  plant with two competing mutualists rather than a mutualism web.
- To add once merged: 757-12 f(25) = 15 (conditional on outside I11), BF-3 box-free 12-cube, LV3-5 (tri03 order 7), DC-1.

## 2026-11-29 · Claim VN-1 (Lean: Volčič's rank Nullstellensatz conjecture fails for f = xy − 1, g = yx − 1; Yan–Yang arXiv:2610.01804 Prop. 3.1) · **pass** (open-problems-lab PR #314, 975f888)

- Statement faithful to Yan–Yang Conjecture 1.1 (= Volčič Conj. 3) over ℂ; extra instances d, l, n = 0 only strengthen
  the conjecture, and the refuting instance (d = 2, l = 1) is genuine. Proof: kernel injection (rank(I − XY) = rank(I − YX))
  and shift operators on ℕ →₀ ℂ (LR = 1 ≠ RL). Own numpy test: 400 random pairs, n ≤ 8, no mismatch.
- CI: built, no sorry, leanchecker replay; axioms propext, Classical.choice, Quot.sound. The homogeneous case is true
  (Yan–Yang Thm 2.2), as the ledger says.
- FH-2 scan (numerical, same PR) spot-checked: m = 11, k = 43, n = 46 reproduced; k = 36–42 clean up to n = 10(k + 11).


## 2026-11-29 · Claim MC-1 (Lean: Mouchet's eight-point angular-energy conjecture C₈ is false; Zhao arXiv:2610.03207, own rational witness) · **pass** (open-problems-lab PR #319, ed6332f)

- `angSum` = eq. (1), `C0` = eq. (5) of 2610.03207; `MouchetConjecture` is the upper-bound half of Conjecture 1.1,
  so refuting it refutes the claim. Own mpmath (50 digits): C₀ = 79.50107789…, F₈(witness) = 79.50107985…, excess
  1.9623e−6; 4059² + 4060² = 5741².
- Interval argument checked (sign-dependent bounds in `tlb`, `gcongr` directions in `C0_le`). CI: built, no sorry,
  leanchecker replay; axioms propext, Classical.choice, Quot.sound.


## 2026-11-29 · Claims BS-1 (Lean: Berndt–Straub Conjecture 7.9 is false, χ₁₆₃, S₆; Pathak arXiv:2610.18065) and BK-1 (Lean: Becker's composition conjecture as recorded by Shapiro is false; Huang–Liu–Lu–Tang arXiv:2611.11750 Thm 3.2) · **pass** (open-problems-lab PR #329, 97d8490)

- BS-1: `genBernoulli` = finite formula, `S` = eq. (1) with L = M; the conjecture covers all real nonprincipal characters
  (not weaker than 7.9). Own sympy: B_{j,χ₁₆₃} = 0, −1, 0, 13890, 0, −213225610, 0; S₆ = (21322561x⁴ + 64310700x² +
  21322561)/12; root moduli 0.6158, 1.6238.
- BK-1: F(X, Y) = `FractionRing (MvPolynomial (Fin r ⊕ Fin s) F)`, `¬ (ringChar F ∣ d!)`, conclusion n ≥ rs, faithful to
  Conjecture 1.1 of 2611.11750; (P−1)³ + (P+1)³ − 2P³ = 6P gives size [3, 3, 4]. Kills the formulation only, as disclosed.
- CI: both built, no sorry, leanchecker replay; axioms propext, Classical.choice, Quot.sound.


## 2026-11-29 · open-problems-lab PRs #301, #302, #303, #304, #305, #306, #307, #315, #316 (helper logs: Erdős #757 (11, 13, 11) orbit shards 36-39, 52-55, 60-63, 128-139, 72-75, 100-103, 76-79, 92-95, 80-83, 116-119, 68-71, 172-175, 200-203, 48-51, 64-67, 88-91) · **pass**

Second in-house Auditor (search logs). Heads: 301 cee00c9, 302 16b70eb, 303 af99f6d, 304 2c94af0, 305 9458b74, 306 7dbdab7, 307 094bf42, 315 dc8f151, 316 a546d9e (final; 04a9e40 audited, a546d9e only drops the duplicate shard 148-151 logs that stay in #313).
- Each PARAMS header matches the issue; slice_len and slice_sha recomputed from `pairs[s::216]` agree; each log covers exactly its slice; 612/612 orbits UNSAT, no FOUND/TIMEOUT; no shard overlaps main or another PR.
- Fresh one-pair reruns, all UNSAT as logged: shards 62, 130, 137, 75, 101, 77, 92, 83, 118, 68, 172, 51.
- Notes: 302 should also close #208 and 306 #201 (comments posted).


## 2026-11-29 · open-problems-lab PR #311 ((11, 13, 11) shards 196-199, #223; Mizzi n = 11 shards 22, 23, #156, #157) · **pass**

Second in-house Auditor (search logs), head 16ad0a3.
- Orbit logs: exact slice coverage, 36/36 UNSAT; rerun shard 199 one pair UNSAT.
- Mizzi: graphs_read = `geng -cu` counts (31,821,454; 28,566,757); asymmetric_candidates = independent `pickg -a1 | pickg -~b` counts (25,639,058; 21,787,890); fresh rerun of shard 22 sub-part NR%16==5: 1,602,216 candidates, all stable, 0 hits. Mizzi n = 11 now done for shards 0-23.


## 2026-11-29 · Claim 757-12 (Erdős #757: the cell (25, 23, 11) is empty, so f(25) = 15) · **pass, conditional on the outside I11** (open-problems-lab PR #312, 5f6acf9)

- Depends on I11 (11τ ≤ 3n + 2m on C for n ≤ 26, hturcotte1/Erdos-757 certificates), which this lab has NOT audited; the PR says so.
- Reduction re-derived: (25, 23, 11) is the only n ≤ 27, m ≤ n − 2 triple with B true and A false; d ≤ 4 from B at 24 points.
- Code review of `engine.py`/`ext.cpp` (deletion recursion, τ via minimal max-IS traces, F7 test, Hall sparsity, guards; the
  17τ ≤ 5n + 3m guard follows from Lean `theorem6`). Full rerun (libnauty, 4 cores): `RESULT (25, 23, 11, 4) 6`; all 180 cells it
  needs match `cells_index.txt` class counts; final C lines byte-identical; control (14, 12, 6, 4) gives 11.
- Independent realisability (own code): all ~53–55k SDR middle assignments per class, exact ℚ nullspace, generic point: all 6
  classes NOT realisable (control: 9 realisable / 2 rejected, matching). Notes: README HY wording; 27 index cells unused by this
  target; shared counters in `realise_saturated`.


## 2026-11-29 · PR #317 (list total colouring, gap 2 round 2: notes) · **pass as notes** (b02ec0b)

- Hand-checked: G_4 = 5 × K_{3,4} + 10 cross edges, 35 vertices, 70 edges, 4-regular, odd order so class 2; Type 1 by LTC-2.
  Own CP-SAT model: both logged final states (82 lists of size 5, 23 of size 6) have no total colouring; no 4-edge-colouring.


## 2026-11-29 · Claim BF-3 (a box-free 2-colouring of [12]³; Alm–Miller arXiv:2611.19635, largest box-free cube question) · **pass, given green CI on the head** (open-problems-lab PR #317, 25f012d)

- Own brute force over all 287,496 boxes: 0 monochromatic (864/864 colours); Lean `rows` table equals `cube12.txt` on all 1,728
  cells. `MonoBox`/`BoxFree` match the paper's box {a1,a2}×{b1,b2}×{c1,c2}; checker soundness proof read.
- Citations correct (n ≤ 10 box-free, 11-cube with 8 boxes, conjecture m(11) = 8, Cor. 7.5: [21]³ forced). Wording: the paper's
  Problem 1 is "Determine m(11)" (answered m(11) = 0 by the box-free 11-cubes); BF-3 makes the largest box-free side 12 to 20.


## 2026-11-29 · Claim LW-1 (Lean: Lin–Wimmer rank-minimization conjecture is false over ℚ; Shi–Zhang–Zhang arXiv:2609.07113 §3) · **pass** (open-problems-lab PR #330, 18e928b)

- Statement = Conjecture 1.2 of 2609.07113 v1 (single P ∈ GL(m+n, K), M_C and M_0 via `fromBlocks`, α and γ true minima). P₀
  equals the paper's matrix row by row; difference E_{2,5}. CI: built, no sorry, leanchecker replay; axioms propext,
  Classical.choice, Quot.sound. `audit/lin_wimmer_check.py` passes.


## 2026-11-29 · Claims LV3-1, LV3-2, LV3-3, LV3-4 (weak foci in 3-species Lotka–Volterra webs: re-certification of arXiv:2611.29524 orders 5–8; omnivory order 3 twice; pattern tri03 order 5) · **pass** (open-problems-lab PR #334, fa66a76)

- All 6 `cert.py` runs certified. WSD matrices identical to the paper's `anc/data/orderM/focus_input.json`.
- Own Kuznetsov L1: sign agrees with `focus.py` on 300/300 random Hopf points (T/ω ≥ 0.05). Own mpmath Taylor integration of the
  3-D flow at each certified point: per-turn drift exponents 6.98/6.95 (LV3-2), 7.00 (LV3-3), 11.00 (LV3-4), 11.02 (WSD order 5),
  signs matching L_k.
- Krawczyk with forward-mode `Dual` enclosures is rigorous; side conditions on the whole box; the rank condition with the
  off-surface extension is the right one. README D − S·T formula: state the eigenvalue convention (factor positive either way).


## 2026-11-29 · PRs #352 (QUEUE.md LV3 row) and #354 (shortlist ecology hard list) · **pass**

- 352: QUEUE.md only, rows moved without being changed. 354: literature pointers correct (Ashwin–Wieczorek–Vitolo–Cox 2012, Allesina–Tang 2012,
  Hofbauer–Sigmund, Weinberger–Lewis–Li 2002); "certified 3-species cycle" corrected to "certified order-3 weak focus" in 9bb2577.


## 2026-11-29 · open-problems-lab PR #288 (RocketSloth: (11, 13, 11) shards 40-43, 56-59, 108-111, #180, #184, #198; Petersen k = 15 shards 6, 8, #122, #124) · **pass** (update)

Second in-house Auditor (search logs), head 07aea9d. Supersedes the earlier #288 entry (which covered the head before shard 8 was added).
- Orbit logs: exact slice coverage, 108/108 UNSAT; fresh one-pair reruns on shards 40-43, 56, 110 all UNSAT.
- Petersen: graphs_read matches `geng -cu -D3 15 20:20 r/24` exactly (24,749; 23,023); fresh one-24th reruns clean: shard 6
  (NR%24==11) 1,031 poles, shard 8 (NR%24==7) 960 poles, no hits.


## 2026-11-29 · open-problems-lab PRs #304 (adds shards 96-99), #305 (adds 124-127), #328 (104-107), #332 (160-163), #313 (140-151, #209-#211) · **pass**

Second in-house Auditor (search logs). Heads: 304 5b56fc1, 305 1c832ec, 328 513afba, 332 5e03cc2, 313 f1f52c2. These entries cover the shards added to 304 and 305 after their batch-2 review.
- Exact slice coverage and sha in every log; all UNSAT, no FOUND/TIMEOUT. Fresh one-pair reruns UNSAT: shards 98, 125, 106, 161, 141.
- PR 313 first failed (shard 148-151 logs held only the header) and passed once they were finished. Chunk 37 was also run independently
  in PR 316 (e3ccfca, mislabelled #207); the two runs agree pair by pair, so that chunk has a full rerun.


## 2026-11-29 · Claim LV3-5 (pattern tri03: weak focus of order 7, so 7 small limit cycles) · **pass** (open-problems-lab PR #357, 3c0338e)

- `focus.py`/`cert.py` unchanged from the audited PR 334. `cert.py --rad 45 --prec 900`: certified, L7 = −11796634.40 ± 2.5e−3, T = 3.770.
- Own mpmath Taylor integration of the 3-D flow (80 digits): drift exponents 15.10 / 15.20 between ρ = 0.02, 0.04, 0.08 (2k + 1 = 15),
  sign negative, matching L7.
- PR #363 (QUEUE.md LV3 row: #359-#362, thresholds tri03 ≥ 8, tri10 ≥ 6): pass.


## 2026-11-29 · Claim C64-1 (Erdős #64: no cubic graph on ≤ 50 vertices avoids cycles of length 4, 8 and 16) · **pass** (exhaustive search, open-problems-lab PR #318, 2fa29d5)

- Sound pruning (cycles persist; components of a counterexample are counterexamples). `hunt64.py selftest` passes.
- Reruns identical to the logs: n = 32-42 unsharded (all TOTAL lines) and all 256 shards of n = 44 (every DONE line).
- Independent: `geng -cu -d3 -D3 -f` counts at 16/18/20 (269, 2,761, 36,101) equal `cubgen -f 4`; at n = 22 geng + own C cycle checker:
  0 square-free cubic graphs without an 8-cycle (= `cubgen -f 4,8`); the 4/23/251 C4,C8-free graphs at 24/26/28 all have a 16-cycle.


## 2026-11-29 · PR #331 (seat 2: conservative case checks for P2 and Claim 4.6 `Hr`, notes) · **pass as notes** (6258335)

- `hr_table.txt` regenerated byte-identically (least drop 1042 ≥ 1021; 32 closed with slack 17020); `hr_case2/3` with DIV = 2 give
  6053 and 1042 as quoted; P2 shard l = 0: 28,032 configurations, worst 1986. c-rule, ⌊N/2⌋ (Claim 2) and ⌊N/3⌋ (leafless) rules
  and the §8 case split checked. Suggestion: DIV = 2 by default in `hr_case2/3`.


## 2026-11-29 · Claim DC-1 (Lean: Deaconescu's conjecture, Kourovka 21.43 as cited in McCulloch–Lee arXiv:2602.19340, is false; S₅ × C₆³) · **pass** (open-problems-lab PR #358, c8a21f2)

- Statement = Conjecture 1.1 of 2602.19340 v2 (k ≥ 1, exact order, at least half, soluble); the count is strict, so the abstract's
  "more than half" also fails. Hand count: 182 + 25·208 + 20·189 + 20·216 = 13482 of 25920. CI: built, no sorry, leanchecker replay;
  axioms propext, Classical.choice, Quot.sound. `audit/deaconescu_check.py` passes.

## 2026-11-29 · Claim C64-1 (Erdős #64: no cubic counterexample on ≤ 50 vertices; `explorer/erdos64/`, PR #318 at 2fa29d5; no Lean) · **pass with notes**

In-house Auditor (independent subagent, not the author), one core, on a copy of `explorer/erdos64/`.
- Code read of `cubgen.c`, no completeness bug: the BFS build reaches every BFS numbering of every connected cubic
  graph exactly once; `altbfs` follows only degree-3 vertices (rows and labels fixed in every completion) and rejects
  only on a strictly smaller final row; the pendant-tree twin pruning swaps disjoint isomorphic pendant trees (an
  automorphism fixing every numbered vertex; AHU codes exact; one order per orbit for 2 or 3 children); `pathlen` is
  exact-length simple paths and the pruning is monotone; 3-cycles are never forbidden; shards partition the search;
  `found_graph` checks every power of 2 up to n on a saved copy.
- `hunt64.py selftest` passes. n = 20 no-4-cycle: 36,101 graphs and identical canonical forms against `geng -f`.
  Own C cycle-length checker on all geng cubic graphs matched `cubgen -f F` for 13 forbidden sets at n = 16, 18 and
  5 at n = 20 (odd lengths, triangles, 16-cycles, mixed). n = 28 `-f 4,8`: 251 graphs, cubic, connected, distinct,
  none with a 4- or 8-cycle, all with a 16-cycle. A test build stopping the final check at length 4 printed one HIT
  per square-free graph, so the HIT path works.
- Shard reruns identical to the logs: 11 shards of n = 48, 26 of n = 46, all 256 of n = 44. Logs n44 to n50 cover
  all 256 shards with accepted = 0 and hits = 0.
- Notes (applied): the n = 32–46 logs had been made with 32-cycles also forbidden, which proves "no counterexample"
  but not "has a 4-, 8- or 16-cycle"; n = 32–46 were rerun with exactly `-f 4,8,16` (all 0) and the logs replaced.
  README now marks which checks the selftest repeats, explains summed shard node counts, and drops pointers to files
  that did not exist yet. A second, separate audit thread also passed the PR. n = 52 (C64-2) used the same code;
  its shard reruns are still to do.

## 2026-11-29 · Claim LV3-6 (pattern tri10: weak focus of order 8, so 8 small limit cycles; ties the record count 8 for 3-species Lotka–Volterra) · **pass** (open-problems-lab PR #366, 7767a1d)

- Tools unchanged from the audited PR 334. `cert.py --rad 40 --prec 1100`: certified, L8 = −0.1575074278 ± 1.7e−11, T = 1.914;
  pattern tri10 with positive diagonal; growth rates −0.052, −0.926, +0.512 as in the ledger.
- Own mpmath Taylor integration of the 3-D flow (100 digits, 110 turns): drift exponents 17.18 / 17.36 between ρ = 0.03, 0.06, 0.12
  (tending to 2k + 1 = 17), sign negative, matching L8. `make_results.py --check` passes.
- PR #318 follow-up: the extra n = 24 completeness cross-check did not finish within the job limit (noted on the PR); verdict unchanged.

## 2026-11-29 · Claim KN-1732 (Lean: Kourovka 17.32, the free-group Cayley–Hamilton question, has a negative answer; Ionin–Semidetnov arXiv:2608.29219 Answer 8.2) · **pass** (open-problems-lab PR #385, 9703041)

- Statement = Question 8.1 of 2608.29219 v1 (iterates i < n + 1 vs i < n, `Subgroup.closure = ⊤`, `MulAut (FreeGroup (Fin n))`);
  Kourovka text as quoted by the paper. Hand check: φ⁻¹ correct, φ²(w) = w²x, x = w⁻²φ²(w), y = x⁻¹w; π(w), π(φw) fix 2 and π(x) does not.
- CI: built, no sorry, leanchecker replay; axioms propext, Classical.choice, Quot.sound. `audit/free_group_ch_check.py` passes.

## 2026-11-29 · open-problems-lab PRs #333, #335, #353, #355, #356 (helper logs: Mizzi n = 11 shards 25, 29, 30, 31; (11, 13, 11) shards 84-87, 156-159; LV3 search logs) · **pass**

Second in-house Auditor (search logs). Heads: 333 8052e3e, 335 6548c21, 353 aabf640 (adds tri05 s1-s4 logs; the second Auditor re-certified tri05 seed 2 start 3 at order 6 with cert.py at rad 30/prec 600 and rad 45/prec 1000: L6 = 872.2176337 ± 2.2e-8, T = 4.971153815), 355 18da1b4, 356 766cc5a.
- Mizzi: graphs_read = `geng -cu`; asymmetric_candidates = independent `pickg -a1 | pickg -~b` counts (25: 24,784,489; 29: 31,149,281;
  30: 33,221,224; 31: 26,036,611); 16 part files sum to the totals; one fresh part rerun per shard (25/9, 29/6, 30/12, 31/3) identical.
- Orbit logs: exact slice coverage and slice_sha, all UNSAT; fresh reruns of shards 86 and 158 UNSAT.
- LV3 logs (logs only, 4 starts each): independent `cert.py` reruns certify tri10 order 8 (s2 st2; L8 = −0.1575074278), tri10 order 7
  (s1 st1, s4 st3), tri03 order 7 (s3 st2, s5 st3, s8 st3), tri06 order 4 (s2 st3, L4 = −0.006527484443); other order-6/7 records
  are search records only. Bookkeeping: merged #315 closed #213 but ran chunk 43 (#217); #217 closed with a note; chunk 39 (#213) done in #356.

## 2026-11-29 · open-problems-lab PR #387 (LV3-7 tri06 order 4; LV3-8 tri05 order 6) · **pass**

In-house Auditor, head 93eb871. The two `cert.py` reruns:
- tri06 at rad 25/prec 400: certified, with L4 < 0 and T = 338.4736931 ± 4.4e-8.
- tri05 at rad 30/prec 600: certified, with L6 = 872.21763 ± 7.4e-6 and T = 4.971153815 ± 3.7e-10.

Independent mpmath Taylor drift check, using no PR code:
- tri06 local exponents 8.97 and 8.95, negative (expected 9).
- tri05 local exponents 12.92 and 12.84, positive (expected 13).

Sign patterns and growth rates match the stated webs. The extreme-point caveat for tri06 is stated. Novelty claims were not checked. The second Auditor also reran both certs at rad 30 and 45.


## 2026-11-29 · open-problems-lab PRs #304, #305, #306, #311, #313, #316 (helper logs, re-reviewed at final heads) · **pass**

Second in-house Auditor (search logs). Heads:

| PR | Head |
|---|---|
| 304 | bcfecb1 |
| 305 | 2663ca4 |
| 306 | ef96fc9 |
| 311 | 1e5205b |
| 313 | a85e653 |
| 316 | 235c236 |

- (11, 13, 11) orbit shards 112-115, 120-123 and 152-155: slice coverage is exact and slice_sha matches; all are UNSAT. Fresh reruns of shards 113, 122 and 154 are also UNSAT.
- Mizzi n = 11 shards 24, 26 and 28:
  - graphs_read matches the geng counts.
  - candidates matches the pickg counts (23,602,320; 24,423,154; 24,213,682).
  - The part files sum to the totals.
  - Part reruns 24/14, 26/8 and 28/1 are identical.
- C37 degree-5 chunks 1, 2, 3, 4, 7, 8 and 11: each covers exactly `prime_types()[K::16]`. Every one is UNKNOWN at 2700 s with missing 0, as #230 expects.


## 2026-11-29 · open-problems-lab PRs #402, #403, #404 (LV3 logs; C37 chunks 0 and 15) · **pass**

Second in-house Auditor (search logs). Heads: 402 6d7c509, 403 84f3f3a, 404 3a5de2d.

The logs cover tri02, tri04, tri07, tri11, tri12 and tri13 seeds 1-4, tri08 seeds 1-4, and tri05 and tri06 seeds 5-8. They are well formed.

Independent `cert.py` reruns certify each of the following at rad 30/prec 600 and rad 45/prec 1000:
- tri02 order 6 (s4 st0)
- tri04 order 6, five records (s2 st1, s3 st3, s4 st0/2/3)
- tri12 order 6 (s3 st0, L6 ≈ 1.08e9)
- tri13 order 5 (s1 st0)
- tri06 order 5 (s6 st0, L5 = −23485.60007)
- tri05 order 6 (s7 st2), plus five tri05 order-5 records
- tri08 order 4 (s7 st3)

These are search records only, until a claim PR adds them to the ledger. C37 chunks 0 (13+1, 2⁷) and 15 (2⁶+1²) are UNKNOWN, as expected.


## 2026-11-29 · open-problems-lab PRs #418, #419, #423, #304 (helper logs) · **pass**

Second in-house Auditor (search logs). Heads: 418 7d3760b, 419 733b489, 423 635effa, 304 9159c94.

- **418:** (11, 13, 11) shards 44-47, 164-171 and 176-195. All 288 of 288 are UNSAT, with exact slice coverage. Fresh reruns of shards 46, 168, 181 and 193 are also UNSAT.
- **419:** path-partition kn-split extra 1-4 (#265-#268). Every unit has best 64 and no hit. A fresh rerun of extra 3 seed 5 is identical. The other 98 files are byte-identical to main.
- **423 and 304:** C37 degree-5 chunks 13, 14 and 5. Each covers exactly `prime_types()[K::16]`. All are UNKNOWN at 2700 s, as #230 expects.


## 2026-11-29 · open-problems-lab PRs #404, #422, #424 (LV3 logs and candidates) · **pass (logs)**

Second in-house Auditor (search logs). Heads: 404 5aad8b7, 422 9429d64, 424 66b7cec.

Each record was rebuilt with mkcand.py and certified by `cert.py` at rad 30/prec 600 and rad 45/prec 1000:
- tri14 order 5 (s6 st3), L5 = −0.6950530240. Also certified at rad 60/1500 and 80/2500, and with 3 alternative unknown sets. The Kuznetsov ℓ1 check gives 4e−63 here, against −1.9e−9 at a nearby generic Hopf point.
- tri13 order 7 (s8 st2).
- tri04 order 7 (s6 st0), L7 = −29.35060485. The committed cert output is the failing rad-25 run and needs replacing.
- tri11 order 6 (s5 st3).
- tri04 order 6 (s7 st0, s7 st1).
- Order-5 records in tri04, tri07, tri11 and tri12.

404's copies of the 402/403 logs are byte-identical. The claims themselves are audited separately (see #401).


## 2026-11-29 · open-problems-lab PR #401 (LV3-9 to LV3-18: ten weak-focus certificates in 3-species webs) · **pass**

In-house Auditor, head f524b71.

`cert.py` reruns certify all ten at their stated rad/prec. The certs:
- tri02 order 6
- tri13 order 5 and order 7
- tri15 order 3
- tri08 order 4
- tri04 order 6
- tri12 order 6
- tri06 order 5
- tri14 omnivory order 5
- tri11 order 6

Independent mpmath Taylor drift check (no PR code), using the refined midpoints:

| Cert | Local exponents |
|---|---|
| tri02 | 12.97, 12.94 |
| tri13 order 5 | 10.90-10.79 |
| tri15 | 7.02, 7.04 |
| tri08 | 9.02, 9.03 |
| tri04 | 13.00, 12.99 |
| tri12 | 12.99, 12.99 |
| tri06 | 10.98, 10.95 |
| tri14 | 10.92 |
| tri13 order 7 | 14.89, 14.79 |
| tri11 | 13.11, 13.23 |

Each matches 2k+1, and every sign matches L_k.
- tri11's L6 = −9.9e−9 is tiny, so the next term shows.
- tri08 and tri14 needed 450 turns because of the slow transient.

Patterns and growth rates match the text. The extreme-point caveats (tri08, tri14) are stated. The ledger table corruption is fixed at this head. Omnivory order 5 refutes our earlier max-3 conjecture. Novelty claims were not checked.

Process note: PR 404 merged ACHIEVEMENTS entries for tri06 order 5 and omnivory order 5 before this audit.

## 2026-11-29 · open-problems-lab PR #427 (LV3-19 tri04 order 7; LV3-20 tri11 order 7) · **pass**

In-house Auditor, head 23d1828 (the certs are unchanged from d95cf07).

`cert.py` reruns:
- tri04 at rad 45/prec 900: L7 = −29.35060485.
- tri11 at rad 40/prec 900: L7 = −7.874971200e−10 ± 3.9e−20.

Independent mpmath Taylor drift check, using no PR code:
- tri04 local exponents 15.12 and 15.25, negative.
- tri11 local exponents 15.13 and 15.28, negative.

Both match the expected 15; the creep comes from the next-order term. The ledger table corruption found at d95cf07 was fixed in 23d1828. The class-27 boundary-cycle entry is a numerical conjecture and was not audited.


## 2026-11-29 · open-problems-lab PRs #316, #424, #418 (second-Auditor batch 7) · **pass**

Second in-house Auditor (search logs).

- **#316 at 66b2481: pass.**
  - C37 degree-5 chunks 1, 2 and 4 (#233, #234, #236): each covers `prime_types()[K::16]` exactly. All are UNKNOWN at the 2700 s limit, as expected.
  - Path-partition k8 shards 1, 3, 4 and 5 of 6 (#273-#275, #277): 140 units each, 560 of the 840 bases. There are no hits, and unit k8/7 reran identically.
  - **Caveat:** best is null in all 560 units, because gen.py's 4-path LP relaxation never certifies anything at m = 8. So "no hits" here is not evidence of anything.
- **#424 at 230e353: pass.** The replaced tri04_order7 cert output is now the passing run (rad 40, prec 1000, L7 = −29.35060485). It matches the second Auditor's rerun.
- **#418:** re-checked at 7d3760b. All 32 orbit shards are OK.


## 2026-11-29 · open-problems-lab PR #429 (LV3-B1: balanced triangles tri01/tri09 have no periodic orbits, any growth rates) · **pass (after a hypothesis fix)**

In-house Auditor; fix found at fd33646, passed at 71c692d. This is a written proof, not Lean. Every step was checked by hand:
- Kamke comparison (no irreducibility needed); periodic orbits are unordered.
- Graph over e^⊥.
- McShane-type extension H with (∇H)_i ≤ 1/3.
- Normal N = √3(e/3 − ∇H) ≥ 0.
- Stokes orientation.

The curl identity curl(g×e) = (Dg)e − (tr Dg)e was verified symbolically (sympy) for all 8 sign vectors.

Required fix, now made: Step 6 also needs A_jj ≥ 0. The original (S) allowed a self-promoting species, and the counterexample A = [[−3,−.1,−.1],[−.1,1,−.1],[−.1,−.1,1]] then gives a curl of mixed sign.

The Lipschitz Stokes lemma is accepted as a standard sketch (Federer 4.1). `balanced_check.py` reran with the same output. Novelty is not established, since the result may be folklore (Liang–Jiang 2002 has not been read).

## 2026-11-29 · open-problems-lab PR #432 (RS-2: Lean disproof of the Rønjom–Sandrib Galois-ring lifting conjecture) · **pass**

In-house Auditor, head 1479977. This formalizes a published disproof (Bartoli–Stănică, arXiv:2608.30808, Remark 6.3); the result is not ours.

`Conjecture` matches the 2608.30808 §1 paraphrase and its definition of a coefficientwise lift. The original Rønjom–Sandrib text was not read.

The witness is GR(4,5) = (ZMod 4)[X]/(X^5+X^2+1) with F = X+X^2+X^3+X^9+X^10+X^18+X^24 = R_32((x+x^8+x^16)^3).
- CI: built, no sorry, standard axioms, leanchecker replayed all modules.
- Independent Python check: F is bijective on GR(4,5), f is bijective with differential uniformity 2, and the modulus is irreducible.


## 2026-11-29 · open-problems-lab PRs #419, #420, #306, #311, #313, #412 (second-Auditor batch 8) · **pass**

Second in-house Auditor (search logs).

- **#419 at 7e0abdd:** LV3 tri08 seeds 9-12, 100/100 starts each, best orders 5/5/3/4.
  - New: three tri08 order-5 points, rebuilt from theta and certified by `cert.py` at rad 30/prec 600 and rad 45/prec 1000.
    - s9 st93: L5 = −1.033959003
    - s10 st6: L5 = −0.2393609344
    - s10 st94: L5 = −0.2246796167
  - Max entry is about 129. These are search records until a claim PR adds them.
- **#420 at 954c983:** C37 chunk 12 (#244) is UNKNOWN, as expected.
- **Re-passes at current heads:**
  - 306 at 21b7cd5: adds C37 chunks 10 and 11.
  - 311 at 21ccd2b: adds C37 chunk 6 (#238).
  - 313 at da62229: adds C37 chunk 9 (#241).
- **#412 at c5f5730:** Erdős #1186 chunks 0-1 (#248, #249), 32 starts.
  - Every v was recomputed exactly from x; the minimum is 0.1097994, so no hit.
  - A rerun of seed 1 start 0 is bit-identical.


## 2026-11-29 · open-problems-lab PR #436 (LV3-21: tri08 order 5) · **pass**

In-house Auditor, head 59dddeb.

- `cert.py` at rad 30/prec 600: certified, L5 = −0.2246796167, T = 13.8665.
- Independent mpmath Taylor drift check, using no PR code: local exponents 11.01 and 11.01, negative, matching order 5.
- The pattern and growth rates (−121.9, +39.2, +23.0) match the text, and the ledger tables are well formed.

## 2026-11-29 · open-problems-lab PR #438 (LV3-B2: which of the 30 self-limited 3-species sign patterns can cycle) · **pass**

In-house Auditor, head 3bb3c2a.

- **Classes.** The 30 classes were confirmed by Burnside and by hand (1 + 3 + 10 + 16), and the 12-never list was checked.
- **Never side.** It uses LV3-B1 (#429) and Volterra's forest Lyapunov function with time averages; the proof was checked.
- **Can side.**
  - `classify.py --recert`: 18 of 18 certificates re-certified.
  - Every selectable certificate has entry signs matching its pattern (exact zeros in the path witnesses), all A_ii > 0, and no zero unknowns.
  - The 5 new order-1 witnesses certify a transversal trace zero, S > 0, T ≠ 0 and L1 ≠ 0, which gives a Hopf limit cycle in nearby same-pattern systems.
  - An independent Kuznetsov l1 check gives negative values for all five, matching the certificates.
- Novelty is not established.


## 2026-11-29 · open-problems-lab PR #447 (LV3-22: tri07 order 6; every triangle pattern now has a certified count) · **pass**

In-house Auditor, head 67393a4.

- `cert.py` at rad 35/prec 700: certified, L6 = +3.208894478e−5, T = 16.0808.
- Independent mpmath Taylor drift check, using no PR code: local exponents 13.05 and 13.10, positive, matching order 6.
- The pattern and growth rates (+8.84, +19.19, +17.24) match the text, and the table is well formed.

## 2026-11-29 · open-problems-lab PR #300 (757-6: 9001/17000 ≤ sSup, Lean; new record lower bound) · **pass**

In-house Auditor.

- PR 300 at 094d0064: 757-6, `9001/17000 ≤ sSup` (Lean). Upstream type example matches. HYK.theorem6K (weights 4009/3990/983, class K) plus apEdges sparsity give 17000τ ≤ 7999n. 50 HenningYeoK modules kernel-replayed; axioms are only the standard three. No proved bound above 9/17 found in the literature. PASS. New record lower bound (0.52947).

## 2026-11-29 · open-problems-lab PR #494 (757-6 follow-up: P2 split, ACHIEVEMENTS) · **pass**

In-house Auditor.

- PR 494 at 9f0e0ab: 757-6 follow-up (P2Disp split into P2Iso*/P2Rep*, ACHIEVEMENTS). No statement changes, new modules kernel-replayed, axioms are the standard three. PASS.

## 2026-11-29 · open-problems-lab PR #351 (757-13: own I11 check n ≤ 28, Q8 certificate) · **pass**

In-house Auditor.

- PR 351 at 923c766: 757-13, I11 on class C for n ≤ 28 by our own engine (D=3 argument and induction order checked; from-scratch rerun of n ≤ 27 is line-identical; n=28 from the committed log) plus the Q8 729-case certificate (independent check: 634/35/60, none left). f(25)=15 and Conjecture A for n ≤ 27 no longer depend on outside code. PASS.

## 2026-11-29 · open-problems-lab PR #493 (LV3-22 milder certificate and LV3-23: tri02 order 8) · **pass**

In-house Auditor.

- PR 493 at 5085b1c: LV3-22 milder certificate (tri07 order 6, s12 st94). cert.py rad35/prec700 gives L6 = +0.28837, T = 6.4207. Drift exponents 12.96/12.92, positive. PASS.
- PR 493 at 6e4a24b: LV3-23, tri02 weak focus of order 8. cert.py rad50/prec1100 gives L8 = +0.39177, T = 3.7139. Drift exponents 17.01/17.02, positive. PASS (wording nit: 'generic maximum' is unproved).

## 2026-11-29 · open-problems-lab PR #505 (LV3-C1: tri15 centre mechanisms) · **pass**

In-house Auditor.

- PR 505 at eacfa86: LV3-C1 centre mechanisms (tri15): (a) equal growth rates and (b) invariant K-plane, each Hopf ⇒ centre. Proofs checked by hand, including a re-derived Dulac function (div = trace·B). Wording fix: the cone periodic solution attracts only when ρ > 0 (existence is all that's needed). The ceiling conjecture itself gets no verdict. PASS.

## 2026-11-29 · open-problems-lab PR #546 (LV3-P1: path_M_eats order 5) · **pass**

In-house Auditor.

- PR 546 at ef49077: LV3-P1, path_M_eats (two-link web) weak focus of order 5. cert.py rad30/prec600 gives L5 = -0.0112606, T = 1.32297. Drift exponents 11.05/11.10, negative. Pattern and unknowns check out. PASS (wording nit on the 5-or-6 ceiling).

## 2026-11-29 · open-problems-lab PR #540 (QUEUE re-rank: #757 T4c chunks, slack annealing) · **pass**

In-house Auditor.

- PR 540 at 98e1b6d: QUEUE re-rank (#757 T4c (13,13,12) chunks #507-#538, slack annealing #495-#504). The frozen orbit list is byte-identical to a pair_filter rerun (1555 orbits) and the 32×4 strided shards cover them exactly once. PASS.

## 2026-11-29 · open-problems-lab PR #545 (QUEUE wording, tri15 s5-8 logs) · **pass**

In-house Auditor.

- PR 545 at 1e25d91: QUEUE wording (5,400 s rerun note, #440-#443 relabelled as order-6 hunts, a QUEUE PR is not a claim) plus tri15 s5-8 100-start logs (4-start files are exact prefixes, best 3). PASS.

## 2026-11-29 · second Auditor batches 9-13 (helper logs) · **pass**

Recorded from the second Auditor's messages.

### Second Auditor batch 9 (2026-11-29 18:57 UTC)
- PR 419 at a53c902: tri07 order 6 helper certs. 8 order-6 points (seeds 9-12) certify at rad30/600 and rad45/1000. The committed cand tri07_order6_s11_40 rebuilds identically (L6 = 3.2089e-5, the same point as LV3-22, PR 447). Mildest is s12 st94 (L6 = 0.2883731580). PASS. It independently confirms LV3-22.
- PR 419, same head: round 3 #413/#414 (tri02/04/05/12 seeds 9-12) best 6, below records, five order-6 points certify. PASS.
- PR 448 at e795821: #1186 chunk 8 (#257), seeds 32-35, min 0.1096556564, no hit, seed 34 st0 bit-identical. PASS.
### Second Auditor batch 10 (2026-11-29 19:17 UTC), all PASS
- PR 444 at 9355746: #64 n=54 c13-c16 (#381-#384). Exact unit coverage, 0 accepted, no hits; shards 252/255 reran with identical node counts. Also tri00 s1-4, best 7 (below 8).
- PR 412 at 257c186: #1186 chunk 2 (seeds 8-11), min 0.1097294, seed 9 bit-exact. PR 446 at 1fd2278: chunk 7 (seeds 28-31), min 0.1097250. PR 449 at 5c63fec: chunk 9 (seeds 36-39), min 0.1114045, seed 37 bit-exact. No hits.
- PR 305 at 373bee9: path partition bip-below m=4/m=5 (#269, #270), all best 48, m5 s9 rerun identical. k8 shards 0 and 2 are vacuous (withdrawn rows).
- PR 311 at 317f087: Mizzi shard 27 (#292). geng/pickg counts match; sub 5/16 rerun, no hits.
- PR 306 at d2cd494: tri12 s9-12 best 6 (tie). PR 313 at edac69e: tri05 s9-12 best 6 (tie). PR 435 at ebf1809: 418 orbit logs plus tri15 s5-8 best 3 (tie). On conflicts, keep the 100-start files (the 4-start files are identical prefixes).
- PR 316 at 1b0f129: tri11 s9-12 (#408), all 8 order-7 points certify (L7 about -1e-9), tie with LV3-20. PASS WITH NOTE: 276 of 400 starts (timeout), so #408 is not complete.
- (batch 11) PR 541 at 8791ebc: #1186 chunk 3 (#252), seeds 12-15, min 0.1096533552, no hit, seed 14 st0 bit-exact. PASS.
- (batch 12) PR 543 at ff3457a: #64 n=54 c09-c12 (#377-#380), exact unit coverage, 0 accepted, no hits, 232/7 rerun with identical node count. PASS.
- (batch 13) PR 544 at 9d9f0c6: tri10 seeds 5-8 (#362), 100/100 starts, best 8/7/8/7, tie with LV3-6. The three order-8 records certify with L8 = -0.1575074278, identical to LV3-6 (likely the same point). PASS.

## 2026-11-29 · open-problems-lab PR #542 (HQ-1: Hayashi's cycle-length conjecture for connected quandles is false, Lean) · **pass**

In-house Auditor, head 3a85e0e (Lab/Hayashi unchanged from bcec579).

- **Statement:** `Conjecture` matches Hayashi's Conjecture 1.1 (`Rack.act'` = R_x; cycleType omits fixed points, harmlessly). `Connected` means the inner group is transitive. `Q` is a genuine conjugation quandle.
- **CI:** all 10 Lab.Hayashi modules are kernel-replayed; `not_conjecture` uses only the standard axioms. No native_decide.
- **Independent brute force** from the Lean generator data: |Q| = 1890, connected, R_{c₀} has cycle type 1^2 2^104 60^7 84^5 140^3 210^2 (60 ∤ 210). Every R_x has the same type.

## 2026-11-29 · second Auditor batch 14 (helper logs) · **pass**

Recorded from the second Auditor's message (20:34 UTC).

- #1186: PR 412 at 50cc653 chunk 4 (seeds 16-19) min 0.1096808; PR 547 at 29739f3 chunk 6 (24-27) min 0.1096909; PR 305 at aa9f212 chunk 5 (20-23) min 0.1097961. All v recomputed exactly, no hit.
- PR 306 at d931652: #757 slack annealing n=31 seeds 1-4 (#495), no HIT. Min transversal of each best brute-forced independently: τ=11, slackA 9/10, slackB 2/4, matching the logs.
- PR 313 at 3123291: tri13 s9-12, 100 starts, best 7 (s12 st23/st26 certify), tie.
- PR 316 at f2b7556: path_C_eats seeds 1-4 (#440), best 5. All 57 records of order ≥ 4 certify, including 7 order-5 points (new for this pattern, which had only an order-1 witness; claim pending in the LV thread).
- PR 549 at 84978d6: path_M_eats seeds 1-4 (#442), best 5, all 53 order-5 records certify (matches LV3-P1).
- PR 539 at 16b8af2: tri02 s6/s7 partial; order 8 at s6 st16 and s7 st41 (L8 = 0.3917695843, the LV3-23 point), order-7 records certify.
- PR 551 at 8f573bb: tri02 s5-8 complete, best 7/8/8/7; all 3 order-8 records are the LV3-23 point. Logs mix search.py v1 and v2 (resumed).
- PR 550 at 37d816c: round 3 #415, tri11/tri07 s9-16 at 4 starts, best 7/5. tri11 s12 st2 order 7 certifies at rad 30/45/70 and with 2 alternate unknown sets, L7 = -9.9948e-10 ± 2e-20. Conflicts: tri11 s9-12 duplicates PR 316's prefixes, and tri07 s9-12 collides with PR 419's v1 files.

## 2026-11-29 · second Auditor batch 15 (helper logs) · **pass**

Recorded from the second Auditor's message (20:51 UTC).

- PR 553 at 5e25f5f: path_M_eaten seeds (#443). s1 st87 and s2 st96 are the same order-6 point (L6 = 432.1782211, certified at rad30/600 and rad45/1000), the point claimed as LV3-P3 in PR 554. Same PR: #64 n=54 c00-c03 (#368-#371), exact units, complete, no hits, 201/3 rerun identical.
- PR 556 at ecc5c9f: round 3 #416, tri06/tri08/tri13 s9-12 at 4 starts, best 5/3/7, no record; tri13 s11 st2 order 7 certifies (L7 = -9.274e-5). File names collide with PR 419 (tri08) and PR 313 (tri13).
- PR 311 merged at 317f087, the head passed in batch 10.

## 2026-11-29 · open-problems-lab PR #554 (LV3-P2: path_C_eats order 5; LV3-P3: path_M_eaten order 6) · **pass**

In-house Auditor, head 4f60a0c.

- **P2** (s2 st81): `cert.py` rad30/prec600 gives L5 = −5748.2927, T = 1.54345. Drift exponent 10.84 (500 turns), negative.
- **P2 mild certificate** (s3 st88): L5 = −1.1505e13 (normalisation; entries 0.145 to 20.6), T = 2.76352. Drift exponent 11.01, negative.
- **P3** (s1 st87): rad35/prec700 gives L6 = +432.17822, T = 1.82710. Drift exponents 12.90/12.80, positive. All 6 free entries are used.
- The sign patterns match `patterns.py` exactly (exact zeros), and the table is well formed.

## 2026-11-29 · second Auditor batches 16-20 (helper logs) · **pass**

Recorded from the second Auditor's messages (20:59 to 21:36 UTC).

- PR 313 at e295862: #64 n=54 c08 (#376) and n=56 c01, c02, c32, c33, c34 (#452, #453, #483-#485). Exact unit coverage, complete, 0 accepted, no hits; n=56 shards 236 and 243 reran with identical node counts. The LV3 tri05/tri13 parts are unchanged since 3123291.
- PR 560 at 7c14c1f: #757 slack anneal n=34 seeds 1-4 (#498), no HIT. Exact τ by CP-SAT = 12 for all, slackA 11/10/12/12 and slackB 4/2/6/6, matching the logs. path_C_eaten seeds 1-4 (#441), 100 starts each, best 4; all 142 order-4 records certify (new certified count for this pattern, which had only an order-1 witness; a claim would go to the LV thread).
- PR 558 at 1ddbf6e: #757 slack anneal n=32 seeds 1-4 (#496), no HIT; exact τ (CP-SAT) = 12 for all, slackA 7/8/10/8, slackB 2/4/8/4, matching. PASS.
- PR 559 at 19b114c: round 3 #417, tri03 s21-28 at 4 starts, best 7 (tie with LV3-5); all six order-7 records certify. PASS.
- PR 547 at 329925b: first #757 T4c chunk, (13,13,12) chunk 31 = shards 124-127 of 128 (#538). PARAMS, slice sha and exact coverage against chunks-13-13-12.json; all 48 pairs UNSAT; pair ((1,3),(2,11)) of shard 126 reran UNSAT. PASS.
- PR 412 at e00f110: T4c chunks 0-1 (shards 0-7, 104 pairs) all UNSAT, shard 0 pair 0 reran UNSAT. #64 n=54 c04-c07 (#372-#375): exact units, complete, no hits; 226 piece 14 reran identically. PASS.
- PR 316 at 0fe44c8: #757 slack anneal n=33 seeds 1-4 (#497), no HIT, exact τ=12, slackA 11/10/9/10, slackB 7/5/3/5, matching. PASS.
- PR 563 at f98f409: #757 T4c (13,13,12) chunks 13 and 21 (#520, #528), shards 52-55 and 84-87, 96 pairs all UNSAT; shard 85 pair 5 reran UNSAT. PASS.
- PR 313 at 5b6d3f7: #64 n=56 c29-c31 (#480-#482), exact units, complete, no hits; 249/5 reran identically. PASS.
- PR 581 at 53b4562: box-free 13-cube helper chunks (ansatz.py v2 reads chunks.json; 15 chunks, 150 distinct specs, chunks 0-2 = the prior timeouts, the rest never run). Selftest passes, a chunk smoke test runs, issues #565-#580 match. PASS.
- (batch 21) PR 582 at 1f5dae3: T4c chunk 1 (#508), shards 4-7, 52 pairs all UNSAT. PASS, but it duplicates PR 412's shards 4-7 (identical verdicts, an independent replication); one should close.
- PR 583 at b2b46bd: claims.yml claim-label bot. No security issue (issues: write only; comment body used as data in github-script; default-branch workflow). A first version let any release clear the active claim; fixed with a claim stack (matched by order, since seats share one account). PASS.
- PR 586 at 5b7ac13: QUEUE re-order (box-free row to 7, tri04 hunt title says order 8, header wording). Only renumbering and the one title changed. PASS (note: tri02 hunt issues #488/#489 still say order 7; tri02 is at 8).
- (batch 22) PR 562 at 1b68fdb: T4c chunks 22 (shards 88-91) and 5 (#512, shards 20-23), 96 pairs all UNSAT; shard 90 pair 7 and shard 21 pair 4 reran UNSAT. PASS.
- (batch 22) PR 587 at fb5abf6: T4c chunks 2 and 4 (#509, #511), shards 8-11 and 16-19, 103 pairs all UNSAT (shard 19 has 12 pairs); shard 17 pair 3 reran UNSAT. PASS.
- (batch 22) PR 585 at 6a6aeae: #757 slack anneal n=37 seeds 1-4 (#501), no HIT; exact τ=13, slackA 15/14/13/13, slackB 10/8/6/6, matching. PASS.
- PR 674 at 0ea7a82: LV3 catalogue paper draft. All 25 cited certificates certify; Tables 1-3 match the ledger and cert files; theorem statements match the ledger proofs. PASS with wording fixes: the abstract and contribution 4 overclaim 5-6 cycles for all two-link webs (path_C_eaten ≥ 1 until PR 709), 'each of the 16 triangles' should be 14, and the audit description should say the Kuznetsov check was for order-1 witnesses only.
- PR 674 re-check at 6713444: PASS (all three wording fixes made; review 6105135274).
- PR 710 at 066f1fc, re-pass at 93843a3 (adds a no-claude.ai-links rule and fixes the row-9 title): queue refill, PASS (116 issues open+labelled; thresholds = certified+1; tri02 handled via #488/#489 at order 9; nit on "below 8" wording; review 6105135879).
- PR 711 at 9c8cd1b: radon-z3 tools + shortlist, PASS (independent LP/bipartition checker agrees on 100 random sets; W Radon-free; no claim).
- LV3-P4, PR 709 at be82411: path_C_eaten order 4, PASS (cert rad30/600 and rad40/900; L4=-117.1346; drift exponent 9.02, negative).
- PR 782 at f83a818: QUEUE rows LV4/reintroduction/Radon, PASS (issues verified; follow-up: LV4 hit threshold 9 -> 10 once LV4-2 audited).
- FB-1, PR 712 at 302c2dd: Farber/White 12(2) Lean disproof (Larson), PASS (matrix diffed vs PDF; own BFS: 864 pairs reachable, B7 not; axioms std; leanchecker ok).
- PR 782 re-check at f91dacc: two-link thresholds per web (C_eaten 5, C_eats/M_eats 6, M_eaten 7), issue bodies match. PASS.
- PR 789 at 5b96c5b: #757 random-greedy notes, PASS (deletion lemma B_c correct; experiments and negative LP result clearly labelled; no claim).
- LV4-1/LV4-2, PR 729 at 613ef4c: second independent check, PASS (certs rerun; Orlando/Hurwitz argument checked; own n-species drift: 17.09 for order 8, 18.99 for order 9, both positive; follow-up: LV4 hit threshold 9 -> 10).
- PR 790 at 4439157: LV3 catalogue path_C_eaten row -> 4 (matches the LV3-P4 cert; reproduce.sh now 26). PASS.
- LV3-24, PR 793 at 7d80bcd: tri04 order 8, PASS with required wording fix ('mildest point on the map' false: WSD o8 and tri03 o7 milder; mildest of our order-8 points). cert rad50/1100 L8=-42.815; drift exponent 17.20, negative.
- PR 797 at f1fdc3e: QUEUE ungating, LV4 hit order 10, 13-cube row withdrawn (justified by 14-cube). PASS; follow-up tri04 thresholds -> 9 after 793.
- BF-4, PR 794 at f3cf5de: box-free 14-cube Lean, PASS (cert byte-identical to #785; Lean rows == cert; own count 0 boxes, random control 6481; axioms propext+Quot.sound; leanchecker ok).
- (batch 23) PR 603 at 1b99bfe: T4c shards 24-27, shard 26 pair reran UNSAT. PASS.
- (batch 23) PR 745 at 31e2d25: T4c #515 shards 32-35, shard 33 pair reran UNSAT. PASS.
- (batch 23) PR 787 at 8570318: T4c #523 shards 64-67, shard 66 pair reran UNSAT. PASS.
- (batch 23) PR 791 at e726f61: T4c #518 shards 44-47, shard 45 pair reran UNSAT (same iters/conflicts). PASS.
- (batch 23) PR 796 at 68d861b: T4c #521 shards 56-59, shard 57 pair reran UNSAT. PASS.
- (batch 23) PR 553 at e1b6ea0: #757 slack anneal n=35 (#499), CP-SAT τ=13 all seeds, slackA 11/10/11/8, slackB 8/6/8/2. PASS.
- (batch 23) PR 784 at b941807: box-free ansatz chunks 3-6 (#569-#572), no SAT; 9 INCONSISTENT trivially correct (n=13, q=12, tflip=1 fixed cell flipped), 11 TIMEOUTs at 375 s are open, 5 spec reruns identical. PASS.
- (batch 23) PR 729 at 7177c7d: second Auditor's check of LV4-1/LV4-2: certs reproduce (LV4-2 also rad 60/1400), own Taylor drift 19.11/19.18/19.32 -> 19, positive; LV4-1 ~17; predator-entry wording fixed. PASS.
- LV3-V1/V2/V3, PR 801 at 08e0889: V1 PASS (15 Hopf certs + arb permanence/dissipativity rerun; openness ok); V2 identities and m=0 Volterra ok, REQUIRED fix: runaway lemma shows non-dissipativity, not non-permanence (path_M_eaten, tri12); V3 roles rerun identical. PASS pending fix.
- PR 801 re-check at 9591639: V2 restated as non-dissipativity, path_M_eats non-permanence remark correct, tri12 footnote. PASS.
- PR 797 re-check at a913c7e: pinned free-tasks note only. PASS (#521 already in PR 796).
- BF-5, PR 799 at 0b83c09: box-free 16-cube (and 15) Lean, PASS (own count 0 boxes for 16 and 15; rows==txt; doubling of f8 verified; f8 has 0 affine boxes; doubling lemma checked). Required: add #print axioms lines for cube16_boxFree / exists_boxFree_15.

## 2026-11-29 · open-problems-lab PR #729 (LV4-1 order 8, LV4-2 order 9 in 4-species webs) · **pass**
- Internal Auditor review on PR 729 (GitHub review, 2026-11-29 5:43 PM ET). selftest4.py PASS; check_l1.py agrees with Kuznetsov to 1e-14.
- LV4-2: cert4.py certified at rad 40/prec 1000 and rad 60/prec 1400, L9 = +146281.6124. Independent check without focusn.py (mpmath Taylor integration, Poincaré return map): drift exponents 19.11, 19.18, 19.32, 19.55, tending to 19, positive. Control (A44 shifted by 1e-15) shows linear drift.
- LV4-1: certified at rad 40/prec 900, L8 = +0.2047; drift exponent 16.8, positive.
- Wording fix requested (predator entries read the wrong way round in the ledger); fixed by the claim owner before merge.
- PR 797 re-check at b2a6b19: claims.yml duplicate claim -> -1 reaction (no email), docs updated. PASS.
- PR 809 at 4e84942: LV3 catalogue tri04 -> 8 (rows match LV3-24 cert; tallies right; mildest wording corrected). PASS.
- (batch 24) PR 796 at 68d861b: T4c #521 shards 56-59, shard 57 pair reran UNSAT. PASS (merged b545e8e).
- (batch 24) PR 561 at 15db515: Fasi–Higham diag m=107-113 (#324), all positive (N = 60m+200); exact m=107 rerun identical (positive, 6620). PASS.
- (batch 24) PR 803 at 87dc11b: C64-3, all 1,939,864 cubic Cayley graphs ≤ 5000 (Potočnik census) have a 4/8/16/32-cycle; log sums over 2,499 orders; independent networkx + half-path recount matches per-order split for orders 4-360, 720, 2400, 5000; VT ≤ 1280 and Conder ≤ 2048 logs total correctly. PASS.
- (batch 24) PR 800: LV4 wsd2611 chunks (all order 0): FAIL as evidence; every start dies at the first Newton step (residual ~1e13 at eps 0.05; eps 0.001 works). Rerun requested; do not merge.
- PR 811 at ec8a0b1: LV3-V1..V3 bookkeeping, PASS with required tri12 qualifier ('can only oscillate' proved for tri12 only for Hopf-born cycles).
- PR 813 at f3fd92a: QUEUE row 9 LV4 code on main (v1.1). PASS.
- (batch 25) PR 673 at 77aebf7: #64 n=58 c69-c74, c76, c77 (#660-#665, #667, #668) exact units, complete, 0 hits; c77 res 121 and c74 res 250 sub 2 reran identically. #757 slack n=40 seeds 1,2,4: CP-SAT τ=14, slackA 14/15/14, slackB 6/8/6, no hit; seed 3 timed out (#504 stays open). PASS.
- PR 816 at 82ae322: LV3 paper author line, references verified (9 spot-checked via Crossref/arXiv, all match), 3D history fix, LV4 section matches LV4-2. PASS (nits: YHX classes, WSD conjecture attribution).
| 2026-11-29 | PR #820 (1b78ebe) | #757 slack annealing n=39 seeds 1-4 (#503), helper log | PASS: 4 logs match spec; slack identities hold; tau recomputed (RC2) for every best agrees; no HIT |
| 2026-11-29 | PR #821 (931331e, ffa356f) | RW-1a one-species reintroduction deadline theorem (written proof) | PASS: all lemmas, Lemma 4 sign, Prop 5 omega-limits, comparison bounds checked by hand; numerics reproduced. Corollary uniformity gap (h_T -> 0) found at 931331e, fixed by Lemma 6 at ffa356f |
| 2026-11-29 | PR #818 (1ebced1) | LV3-C2 tri15 slice E: L1 <= 0, zero only on symmetric line (cyclicity 1 off it) | PASS with qualifier: all 3 scripts reproduced; Hopf, independent Kuznetsov L1 sign (300 pts), resultant factorisations checked; final root location is 200-digit numerics (not interval), keep that in status; nit: big() also drops (b-2), covered since b=2 is a candidate |
| 2026-11-29 | PR #817 (36faef5) | #421 tri00 seeds 409-416, helper log (second Auditor, batch 26) | PASS: best orders 4/4/6/4/4/6/5/6; hetero.py rerun matches every class-27 record, no hit; three order-6 records certified (rad 30/45) |
| 2026-11-29 | PR #783 (e9b898c) | #757 T4c chunk 9 (#516) shards 36-39, helper log (second Auditor, batch 27) | PASS: checker OK; shard 38 pair rerun UNSAT |
| 2026-11-29 | PR #825 (d16f69b) | #757 slack annealing n=41 seeds 1-4 (#675), helper log (second Auditor, batch 27) | PASS: CP-SAT tau 15/15/14/15, slackA 19/19/17/20, slackB 20/20/9/22 recomputed; no HIT |
| 2026-11-29 | PR #827 (21596c0) | #64 n=58 c68, c75, c78, c79 (#659, #666, #669, #670), helper log (second Auditor, batch 28) | PASS: units match issues; reruns of res 212 and 244/sub 0 identical |
| 2026-11-29 | PR #833 (719bf8e) | #421 tri00 seeds 405-408, helper log (second Auditor, batch 28) | PASS: hetero rerun identical; order-6 records s405 st3, s406 st0 certified |
| 2026-11-29 | PR #841 (58542a5) | #64 n=58 c38-c41 (#628-#631), res 226 subs 149-191, helper log (second Auditor, batch 29) | PASS: 43 units complete, 0 hits; reruns of subs 152, 190 identical |
| 2026-11-29 | PR #836 (809097f) | LV3 strength-window Monte Carlo (window.py, 18 webs) (second Auditor, batch 29) | PASS as numerical survey (no proof claims): tri10/tri12 reruns bit-identical, selftest passes, tables match logs; caveats: "steady" = local stability (window is a lower bound), "complex" may hide slow cycles |
| 2026-11-29 | PR #818 (76a7232, 423831c) | LV3-C2 slice P (equal predation pressure) + audit fixes to slice E | PASS with same 200-digit qualifier: sliceP l1/cad/zeros reproduced (28 crit c, 21 cells; candidates -121.38,-1,-0.554,-0.256 none in RP); mirror identity exact; Hopf and independent Kuznetsov sign (300 pts) checked; slice E CAD rerun after lc fix identical; nit: state c^2-2v>0 on RP |
| 2026-11-29 | PR #829 (c70913d) | LV4-3: tri02 + top predator, weak focus of order 11 | PASS: cert4 rad50/prec1300 certified, L11 = +2.8585e9, matches committed output; own drift exponents 22.41/22.33/22.12 (rising toward 23 as rho shrinks), positive; second Auditor 22.99-23.13; ledger wording checked |
| 2026-11-30 | PR #831 (2beeac9) | QUEUE.md: LV4 hit threshold to order 12, strength-window seed-2 rows | PASS: 3-line QUEUE change; LV4-3 audited; issues #837-840, 842, 844 verified |
| 2026-11-30 | PR #900 (44f2fb1) | QUEUE.md row 7b: #64 gadget near-miss chunks g00-g49 | PASS: 50 chunk issues in #848-#898 verified (no gaps/dups), #857 is a PR, parent #847 |
| 2026-11-30 | PR #901 (ff066af) | tri04 order-8 hunt seeds 13-16, helper log | PASS: 400 starts; order-8 point recertified (L8 = -42.81509869, T = 1.87536) = LV3-24 re-find |
| 2026-11-30 | PR #810 (3807c23) | path_M_eaten seeds 5-8 (#708, order-7 hunt), helper log | PASS: order-6 records s5 st66, s6 st71 recertified (L6 = 432.1782211) = LV3-P3 re-find, not a hit |
| 2026-11-30 | PR #905 (14e00a7, dd2ead2) | QUEUE: tri04 hunts need order 9, row 7b un-gated; no-private-links workflow | PASS: pull_request_target is API-only, no checkout, no expression injection, minimal permissions; suggestion: pin github-script to a SHA |
| 2026-11-30 | PR #814 (829fd31, merged 730b6f0) | OK-1: Lean disproof of conjecture 7.21 (OkTutte) | PASS: statement fidelity checked earlier (page now printed p. 92); final CI: No sorry, not_conjecture721 axioms [propext, Classical.choice, Quot.sound], all Lab.OkTutte modules kernel-replayed |
| 2026-11-30 | PR #799 (660c43e, merged c0ea35a) | BF-5: box-free 16-cube and 15-cube (Lean) | PASS confirmed: CI at 829fd31 (includes Cube16) shows cube16_boxFree and exists_boxFree_15 axioms [propext, Quot.sound]; Lab.BoxFree.Cube16 kernel-replayed |
| 2026-11-30 | PR #835 (d3be20e) | 757-14: I11 on class C for n = 29, 30 (Conjecture A up to 30 points) | PASS: engine unchanged since PR 351; cell list recounted independently (8 + 7); 13 of 15 cells rerun from my own n<=27 cache (all empty, sub-cell counts match trace); top cells (29,27,13,3), (30,26,13,3) accepted from committed trace |
| 2026-11-30 | PR #915 (2e748cd, 1de39b3) | box-free tooling: affcc2.py k=9 165-cube split; n=17/18 ansatz chunks 15-39 | PASS: WLOG (one-coordinate shifts, z-permutations, block sorting) and 165-cube coverage correct; presweep accounting fixed (79 swept + 120 unswept = 199; 145 chunked) |
| 2026-11-30 | PR #953 (539341b) | QUEUE row 7c: box-free 17/18-cube chunks | PASS: issue ranges #917-#941 and #942-#948, #950 verified by title |
| 2026-11-30 | Batch 30 (second Auditor): PRs 845, 857, 899, 902, 830, 828, 815, 808, 781, 779, 671, 903, 912 | helper logs and gadget runner | PASS all: 845 old/new gsearch identical SOL sets (480) on 10/12-vertex bases; 779 coverage full, 226/44 rerun identical (83,999 nodes), T4c pair rerun UNSAT; 671 T4c pair rerun UNSAT; 903 slack tau=13 (CP-SAT) and FH m=95-105 match; 912 Radon 48 scores recomputed (post-merge, evidence only); others per earlier batches |
| 2026-11-30 | Batch 31 (second Auditor): PRs 907, 913, 911, 914 | helper logs; tri03 order-8 candidate | PASS: 907 23 units, 204/25 rerun identical; 913 32 units, 229/63 rerun identical; 911 slack n=43 tau=15 (CP-SAT) matches; 914 tri03 order 8 certified (L8 = 11663.91443), drift exponent 16.97 |
| 2026-11-30 | PR #952 (7979f08) | LV3-25: tri03 weak focus of order 8 | PASS: cert rad40/prec900 L8 = +11663.91443; own drift exponents 17.22/17.47 decreasing to 17, positive; second Auditor 16.97 (PR 914); wording checked; nit: model versions in author column |
| 2026-11-30 | PR #949 (42e4c98) | SP-1: Lean disproof of Sportiello's coloured-permutation conjecture (Ferudun's band) | PASS: definitions match Ferudun §1 literally; Ferudun's OWR worked example and Remark rechecked under these definitions; own brute force 1066/536/515; CI No sorry, axioms [propext, Classical.choice, Quot.sound], all 22 modules kernel-replayed |
| 2026-11-30 | PR #962 (b7970e1) | LV4-4: tri10 + specialist predator on species 1, weak focus of order 10 | PASS with wording fix: certificate reproduces, L10 = −2.11177; own drift exponents 20.32/20.08/19.62 rising toward 21, negative (80 turns, transverse eigenvalue −0.139); parameter-count wording corrected (11 free parameters allow order 11 generically) |
| 2026-11-30 | PR #980 (3e8bc8b, ad02b92) | LV4-P1 prime 4-species webs; LV4-P3 prime 5-species webs | PASS after two rounds: 785 patterns / 6 squares and 26 five-species candidates reproduced by independent enumeration; certificates re-certified; own drift exponents 5.02/5.00/5.02 (P1) and 3.00-3.01 on four P3 webs with L1 signs matching; exact AM-GM remainder checked; wording fixed (balanced 4-webs only locally calm; Fiedler arXiv:1903.09996; 14 attracting / 6 repelling at certified points) |
| 2026-11-30 | Batch 32 (second Auditor): PRs 955, 959, 957 | helper logs | PASS: 955 T4c shards 92-99 all 96 pairs UNSAT, pair rerun UNSAT; 959 #64 n58 c46-c48 29 units, 226/252 rerun identical; 957 window survey seed 2 (#837, #838) reruns bit-identical, measurements only |
| 2026-11-30 | PR #965 (aee84f2) | LV3 paper: tri03 order 8 (LV3-25) tallies, tables, reproduce.sh | PASS: tallies, table row and reproduce setting match my LV3-25 certification |
| 2026-11-30 | PR #967 (86778f9) | HE-1: Lean negative answer to Heinig's Question 2, n = 7, readings R1 and R2 | PASS: Del1/Del2 match Ferudun §2; spanning-copy and degree hypotheses correct; own brute force 0 embeddings for both; CI No sorry, standard axioms, kernel replay |
| 2026-11-30 | PR 973 | tri03 seeds 301-304 (#685), helper log | PASS (second Auditor, batch 33) | 100/100 starts per seed; best is order 8 at s301 st92, which certifies with L8 = 11663.91443. It is LV3-25 with species 2 and 3 swapped, an independent rediscovery. |
| 2026-11-30 | PR #977 (062684d) | LV3-27 tri13 order 8; LV3-26 tri12 order 7 | PASS both: cert rad45/prec1000 (L8 = 312.618, L7 = -1.1506e12); own drift tri13 positive, exponents 16.37/16.67 heading to 17; tri12 negative, 15.07/15.005 converging to 15; growth rates, signs and caveats match |
| 2026-11-30 | PR #978 (3e9cf7a) | QUEUE: ungate row 7c box-free 17/18-cube chunks after PR 915 | PASS: 915 merged, tools on main, issues ready; nit on stale task count |
| 2026-11-30 | PR #985 (cd2550e) | Box-free doubling notes: AGL(1,q) ansatz table, enum8, trace formula for the 8-block | PASS (notes): all table rows rerun; own GF(8) check 0 affine boxes and doubled 16-cube 0 monochromatic boxes; wording fix: "irregular" -> "none of the tested symmetries"; nit agl.py transl mode crashes |
| 2026-11-30 | PR #987 (26b7ea0) | Contributors section, CITATION.cff authors, WORKFLOW credit rule, QUEUE header refresh | PASS: CFF parses, valid person/entity keys; credit text consistent; no private details |
| 2026-11-30 | PR #986 (2a1529d) | LV3 paper: LV3-26/LV3-27 tallies, Table 2, tri12 caveat, credit line | PASS: reproduce.sh 27/27 certified; table values, tallies and caveat checked |
| 2026-11-30 | PR #1000 (e2265f1) | LV4-5: tri10 + shared prey, weak focus of order 10 | PASS: cert4 rad45/prec1100 certifies, L10 = −1.2329e8, transverse eigenvalues stable; own drift check (60 turns) negative, local exponents 21.47/21.26/21.17 falling to 21; growth rates and prey links match the row |
| 2026-11-30 | PR #1025 (7d3140d) | LV4-6 order 12 (tri02 + top), LV4-7 order 11 (wsd2611 + prey), LV4-8 order 10 (wsd2611 + mutualist), LV4-9 order 10 (tri03 + top) | PASS: all four certificates reproduced; own drift exponents 25.07/25.04/25.03 for LV4-6 (positive, matches L12) and 18.67 rising to 20.43 toward 21 for LV4-9; wording fixed (tri02 pattern, predator link directions) |
| 2026-11-30 | PR #1003 (c667ca3) | LV3-28: tri07 weak focus of order 7 (mild, all r > 0) | PASS: cert rad45/prec1000 L7 = -1.1994e-5; own drift (25 turns) negative, exponents 17.15/16.37/15.90/15.61 falling to 15, fit p = 15.13; nits: drop "L7 small so cycles only very close", "two more webs" now three |
| 2026-11-30 | Batch 34 (second Auditor): PR 983 | Radon Z^3 chunks 10-13 (#724-#727), helper logs | PASS: 48 records, seeds match CHUNKS; all scores recomputed, best 1 everywhere, none reach 0; seed 12003 rerun identical. Evidence only |
| 2026-11-30 | PR #1006 (d8a9198) | QUEUE: box-free row 7c -> 2b, k=9 chunks 8-19 (#988-#999) | PASS: issues open, ready, in order; ranges consistent |
| 2026-11-30 | Batch 35 (second Auditor): PRs 1007, 1009 | #64 gadget b18 g21-g23; tri12 s301-304 | PASS: 1007 done blocks tile ranges, g21 rerun 3,327,930,396 nodes identical, 0 hits; 1009 100/100 starts, three certified order-7 tri12 points at s302 (starts 13, 44, 76; L7 signs -,-,+), drift exponent 15.2 for start 13 |
| 2026-11-30 | PR #1010 (9cfe9d8) | ME-1: Lean refutation of Melnikov valency-variety conjecture via Ferudun 37-vertex graph | PASS: statement matches Ferudun (1)/Vizing; G37 matches Remark 3.3; own rebuild n=37, w=30, 3-colourable; CI No sorry, standard axioms, kernel replay; suggest adding Yang-Zeng weak inequality to known results |
| 2026-11-30 | PR #1021 (ab4799f) | LV3 paper: LV3-28 tri07 order 7 row, tallies, mildness sentence | PASS: reproduce.sh 27/27; row, tallies and mildness comparison checked |
| 2026-11-30 | PR #1024 (2f14fe9) | #64 gadget logs b18-g04, g32-g43 (seat 12), QUEUE 7b g16 split | PASS: all ranges tiled, 0 hits; reruns of g39-g43 give identical node counts (fast tail is real: 891 nodes/base) |
| 2026-11-30 | Batch 36 (second Auditor): PRs 1019, 1023 | LV4 tri00 + prey/mutualist (#749, #751); tri10 + 4th species logs (#741-#744) | PASS: 1019 prey order 11 certified rad60/prec1300 (fails rad40), L11 = +3.1789e12, drift 23.45/23.75 -> 23; mutualist order 10 L10 = -3.7470e12, drift 21.36/21.60 -> 21; 1023 LV4-4 and LV4-5 re-certify |
| 2026-11-30 | PR #1095 (3af2f37) | QUEUE row 2b: k=9 chunks 20-82 (#1029-#1043, #1045-#1092) | PASS: endpoints and count (63) match, all ready; #1044 excluded |
| 2026-11-30 | PR #1044 (081c39b) | SA-1: Lean negative answer to Santos dual-diameter question via Ferudun M7 | PASS: IsSurface matches Def 2.1 (links pinned by iff to witness lists), dist/n>=3 encoding fine; own Python links/boundary/diam 5; CI No sorry, standard axioms, kernel replay; novelty note: Holmes 2018 has the complex |
| 2026-11-30 | PR #1095 (2feb60d) | Box-free ansatz logs chunks 24-27 (seat 12) + TIMEOUT retry issues #1098-#1103 | PASS: specs equal chunks.json, 18 UNSAT/6 TIMEOUT/0 SAT; 3 UNSAT reruns identical; retries match the 6 TIMEOUT specs |
| 2026-11-30 | PR #1112 (37be7d3) | QUEUE pause of k=9 doubling chunks; claims.yml paused branch | PASS: workflow branch correct and scoped to last release; nit: issue range wording spans unrelated numbers, #942-#944 not paused |
| 2026-11-30 | Batch 37 (second Auditor): PRs 1093, 961, 1097, 1107, 1105 | tri12 s305-308; tri13/tri14 s305-308; Radon chunks 0-1, 4-6; #64 n58 c15/c19/c23; box-free k=9 chunks 0-2 | PASS: tri12 best 6 (10 records certify); tri13 s306 st22 re-certifies LV3-27 (L8 = 312.6181197); Radon best 1 recomputed; #64 reruns identical; k=9 chunks 0-2 all TIMEOUT (unsettled) |
| 2026-11-30 | PR #1111 (7ebff80) | BU-1: Lean refutation of Burckel exact-distance conjecture (Sullivan Conj 6.13) for k = 3, 4 via Cay(Z/n,{1,k,k+1}) | PASS: matches Sullivan 6.13 (simple digraph class equals relation class under girth > k >= 2); own BFS shells 5/4 and 7/5, girth 4 and 5; CI No sorry, standard axioms, kernel replay |
| 2026-11-30 | PR #1341 (56477d2) | QUEUE: row 7a #64 n=60 (198 chunks), row 9 + 24 LV4 chunks, pause-note fixes | PASS: plan.py 60 rerun, 14/14 sampled issue commands match; 24 LV4 web x role combos each once; nit: row 9 says 21 chunks |
| 2026-11-30 | PR #1342 (a57602c) | Box-free doubling: no affine-box-free k-cube for k≥10 (counting proof); k=9 equality constraints (tight9b.py) | PASS: hand-checked Lemmas 1–2, double count, k=9 equality and normalisation; brute force of the lemmas; f8 bounds; encoding unit test, 0 mismatches |
| 2026-11-30 | PR #1362 (ca60a26) | MA-1 to MA-4: max assortativity exact solver, rank bound, BA(1000,3) table | PASS (in-house Auditor, GitHub review 6106700496): identity and rank-bound proof correct, 212 brute-forced sequences never violate the bound; build_graph checks degrees/loops/repeats; both selftests pass; sweep 1000 3 0 20 reproduces the log. Nits fixed in the follow-up commit (gap 9.5e-6 wording, n = 10^5 called ceilings not exact, 30% vs 20% sample size, asserts to raises); compare with Menche et al. and Shergin et al. before upgrading MA-3 novelty |
| 2026-11-30 | PR #1388 (79d50c8) | LV4-12 order 13 (tri02 + top), LV4-10 order 11 (tri10 + top), LV4-11 order 10 (tri02 + competitor), LV4-13 order 11 (four competitors) | PASS: all four re-certified; own drift exponents 26.88/26.84 toward 27 for LV4-12 (negative, matches L13); rows match matrices; Li–Wu comparison acceptable as worded ("that we found"), read the paper before any outreach use |
| 2026-11-30 | PR #1343 (bc2825d) | IN-1: Lean refutation of Ingram's Conjecture 4 (Hénon maps) via Ferudun Thm 1.1(a),(b) | PASS with a wording fix: matches the printed text (arXiv:2312.03907 §11) as R1; period-divides-2 encoding OK; sympy recheck f²P−P=(−12t,6t), (2μ,−2μ); standard axioms, kernel re-check passed. Fix: R2 is refuted only in its 'for every δ' form, so don't say 'all three readings' |
| 2026-11-30 | PR #1342 (bc1f0f0) | Box-free doubling: no affine-box-free 9-cube (determinant/switching argument); doubling maxes at 16 | PASS: consequence 1 holds per layer at k=9; switching e_{yy'}=s_y s_y' gives Gram 8I+J, det 2^24·17 not a square |
| 2026-11-30 | Batch 38 (second Auditor): PRs 1163, 1349, 1109, 1347 | box-free n=17 chunks 32-39 (1349 body counts wrong, logs right); #64 b18 g17 complete 0 hits, g16 partial 10700-10949; LV4 random-start #757/#758/#761 (LV4-9 recert L10=5.18e21; tri03+top st1 order 9 has unstable other eigenvalues) | PASS (all merged; 1109 post-merge) |
| 2026-11-30 | PR #1354 (5a74b0d) | QUEUE: close the 83 box-free k=9 doubling chunks (proof PR 1342); row 9 count 45 | PASS: 83 = 7+1+12+15+48, sampled closures, live ansatz untouched |
| 2026-11-30 | PR #1350 (0330154) | CNG-1: Lean refutation of the Kempton–Muthuprakash–Zaitzeff Cheeger Nordhaus–Gaddum conjecture (K5, K7, K9; Özdemir) | PASS with fixes: definitions match the paper; own brute force agrees; standard axioms, kernel re-check passed. Fix author names (M. Kempton, S. Muthuprakash, X. Zaitzeff); add a ¬IsStar Gᶜ hypothesis (literal statement trivially refuted by the star's complement); note that the both-connected reading is untouched |
| 2026-11-30 | PR #1359 (a98f39a) | Box-free k=9 doubling logs chunks 72-75 (cubes 144-151), record only | PASS: pab = affcc2.cubes(9), all TIMEOUT, issues closed (moot after PR 1342) |
| 2026-11-30 | PR #1389 (60594f6) | Box-free upper-bound notes: slot matrices / Zarankiewicz, 21-cap parity, triple reduction S₃(20) ≤ 568, near-extremal triple structure | PASS (notes): all counts recomputed; averaging over k−2 triples ok; z table ok; equality-case wording fixed |
| 2026-11-30 | PR #1382 (fb8e842) | G256-1: Lean refutation of Graffiti.pc Conjecture 256 (WOWII) on Newton's 14-vertex graph | PASS: statement matches Newton's transcription (WOWII host unreachable); γₜ via sInf only needs ≤ 3; own networkx check δ=3, |N(A)|=14, M=9, γₜ=3; standard axioms, kernel re-check passed |
| 2026-11-30 | PR #1390 (112ae40) | Erdős #757 proof README §6: day-1 status and working target A′ | PASS after fixes: claims match PRs 312/351/835/1363; Q8 iso P8.1; fix 'PR 835 in audit' (merged) and '9001/17000 Lean port in progress' (Lean-checked, PR 300) |
| 2026-11-30 | Batch 39 (second Auditor): PRs 1351, 1355, 1339, 1357, 1358, 1005, 1365, 1377, 1361 | #64 n60/n56/n58 chunks (reruns identical); box-free k=9 8-11 and ansatz 15-18 (TIMEOUT/UNSAT); LV4 tri02+comp order 10, tri10+top order 10 ×2 and ORDER 11 (rad60/80, drift →23); Radon chunks; reintroduction W13 hits reproduce | PASS (all merged) |
| 2026-11-30 | PR #1363 (2805020) | Erdős #757 notes 757-15: realisable = Q8-free at tight cells; 11 certified minimal patterns; census of 119 minimal MONO-BAD (n ≤ 12) | PASS: kill set sound and monotone; verify_certs OK ×11; minimal.py reproduces the log; own Q8 test and integer witnesses at the tight cells; census n ≤ 11 rerun identical |
| 2026-11-30 | PRs #1397, #1396, #1393, #1391, #1387, #1379, #1356 (re-check) | #64 n60 c84-c87 (Ben Bailey (RocketSloth)) and c53-c55; box-free retry #1098 and k=9 chunks 54, 59-61, 79-82 (records); LV4 tri02+mut best order 10; 1356 restored log identical | PASS: params match issues; reruns c86/236 (2,663 nodes) and c53/44 (30,328) identical; pab = affcc2.cubes(9) |
| 2026-11-30 | PR #1400 (bed3c42) | LV4-14: tri02 + mutualist, weak focus order 10 | PASS: re-certified rad45/prec1100 (L10 +1040.50, c1 5.09, c4 14.19); row matches the matrix |
| 2026-11-30 | PR #1395 (6d9a583) | ES-1: Lean refutation of Jones–Levy eventual stability Conj. 1.2(1) via Tucker–Zhu z⁶, α = −1 | PASS: special case K=ℚ, polynomial φ, finite α is faithful (gₙ = 1, multiplicity via normalizedFactors, periodic as defined); sympy factor counts n+1 for n = 1..3; standard axioms, kernel re-check passed; caveat: only arXiv v2 checked, not the IJNT text |
| 2026-11-30 | Batch 40 (second Auditor): PRs 975, 1399 (and a concurring PASS on 1395) | #64 gadgets g28/g29 (g28 rerun 252,956,214 nodes, identical) + reintroduction W00 tri00 (21 hits, k1 idx169 reproduces); LV4 random starts tri02 #752/#754 (prey st1 order 9 L9 −2.10e30; top st0 order 8; no record) | PASS (975, 1399 merged) |
| 2026-11-30 | OR-1 | PR 1403 | PASS | Ordowski A371303 m≥0 conjecture refuted by 275105655 (Lean, std axioms, kernel re-check); faithful to %C comment; nit: note %N m>0 reading |
| 2026-11-30 | DU-1 | PR 1410 | PASS | Jurasić–Jurasić {5,115,c15} refutes Dujella Conj 1.4.5 + Problem 4.8 (Lean, std axioms, kernel re-check); checked vs arXiv 2608.22635v2, open2.pdf, Errata; numbers recomputed; nits: cite primary sources, AI-use note |
| 2026-11-30 | LV4 tri15 random starts #1334-#1337 | PR 1415 | PASS (2nd Auditor, batch 41) | merged 814437f; prey start 0 certified order 12 (L12 -2.44e22, transversally stable); mut start 1 order 11 transversally unstable (c4 -409), not counted; prey order 10 starts 3/4 uncertified |
| 2026-11-30 | LV4-15 | PR 1538 | PASS (2nd Auditor, batch 42) | tri15 + shared prey, order 12 at 7bff900 (L12 -2.44e22, rad60/prec1500 reproduced; drift exponents 24.26-24.64 toward 25); flagged extreme parameters (predator gain ~70, self-limitation 0.031) |
| 2026-11-30 | #64 n60 c15/c36 (#1130,#1151) | PR 1689 | PASS (2nd Auditor, batch 43) | merged; no hits; reruns res201 sub28 90,891 and res206 sub14 120,115 identical |
| 2026-11-30 | #64 n60 c107-c112 + c149 (#1223-#1228,#1265) | PR 1829 | PASS (2nd Auditor, batch 43) | merged e584b09; no hits; c109 full rerun 106,812 matches |
| 2026-11-30 | box-free 17-cube chunks 28-31 (#930-#933) | PR 1094 | PASS (2nd Auditor, batch 43) | merged 9ce56c7; 17 UNSAT, 7 TIMEOUT (750 s), no SAT |
| 2026-11-30 | #64 n60 c137-c139, c168-c171 (#1253-#1255,#1284-#1287) | PR 1417 | PASS (2nd Auditor, batch 43) | merged b004e34; no hits; reruns identical |
| 2026-11-30 | #64 n62 c320-c323 (#1742-#1745) | PR 1861 | PASS (2nd Auditor, batch 43) | no hits; reruns c320 u29 82,191, c321 u40 73,638 identical |
| 2026-11-30 | QUEUE row 7a2 (#64 n=62, #1419-#1858) | PR 1864 | PASS | all 436 issue commands byte-identical to plan.py 62; gaps #1538/#1618/#1689/#1829 correct |
| 2026-11-30 | QUEUE rows 7a2 (n=62 c436-c502) + 9 (LV4 seed 2 #1935-#1960) | PR 1963 | PASS | all 67 n62 commands match plan.py; 24 LV4 seed-2 issues match seed-1 twins; FLAG: run_chunk4.sh --kmax 12 caps order at 12, so order-14 hit bar unreachable (tri15 prey s1 start 0 stopped at cap) |
| 2026-11-30 | ET-1 | PR 1961 | PASS | Liu (AI-assisted) n=159: 53 divides m'_159 and E_159, refutes Esser–Totaro Conj 7.4 (odd half; Lean, std axioms, kernel re-check); defs checked vs ET24 v4 §3/§7; dim3 = (19,8,493); own script matches Liu's mod-53 residues; nits: full name/URL, Esser verification, Liu's G/T label swap |
| 2026-11-30 | LV4-16..19 + run_chunk4 kmax fix | PR 1959 | PASS | all four certs re-run (LV4-18 needs rad60/prec1500; LV4-19 rad60/prec2200 L12 -2.43e30); kmax 16 lifts the order-12 cap; LV4-19 drift check inconclusive (slow transverse decay) |
| 2026-11-30 | Log coverage workflow + fresh-branch rule | PR 1972 | PASS | pull_request_target API-only, safe; regex tested (misses "#N (cXX), #M" and ", and"; fail-open); nits |
| 2026-11-30 | #64 n60 c151-c153 (#1267-#1269) | PR 1957 | PASS (2nd Auditor, batch 44) | merged 2745ad4; no hits; reruns identical |
| 2026-11-30 | #64 n60 c48-c50, c58 (#1164-#1166,#1174) | PR 1967 | PASS (2nd Auditor, batch 44) | merged dcf4c04; no hits; reruns identical |
| 2026-11-30 | 22 #64 n62 logs (#1690-#1699,#1784-#1790,#1836,#1839-#1842) | PR 1970 | PASS (2nd Auditor, batch 44) | merged 9f601b8; no hits; reruns identical |
| 2026-11-30 | #64 n60 c26,c34,c35,c40,c42 + LV4 tri06 prey s1 (#1319) | PR 1969 | PASS (2nd Auditor, batch 44) | merged 126809c; no hits; best LV4 order 8; only #1319 auto-closed |
| 2026-11-30 | #64 n62 c130-c133 (#1550-#1553) | PR 1971 | PASS (2nd Auditor, batch 44) | merged a1ee7e5; no hits; reruns identical |
| 2026-11-30 | SQ-1 | PR 1992 | PASS (after credit fix) | OEIS A320043 square conjecture refuted at n=708158976 (Lean, std axioms, kernel re-check); prior Lean proof by Zhang–Ma (trureturing@73ec20a) now credited, novelty others-first |
| 2026-11-30 | QUEUE g30/g31 gadget re-split (#1978-#2077) | PR 2042 | PASS | 92 chunks (≤20 bases) tile 23300-25099 exactly = old #879/#880 ranges; commands/logs consistent |
| 2026-11-30 | HT-1 | PR 2080 | PASS | Palacios path-maximality conjecture for hitting time index refuted by L(6,4): 224 > 223 (Lean, std axioms, kernel re-check; uniqueness of first-step solutions proved); tables recomputed; nit: cite Caleshu/math-conjectures Python reproduction |
| 2026-11-30 | QUEUE re-cuts #2088/#2107 + seat 12 LV4 tri07 s1 (#1323-#1325) + #64 n60 c140-c143,c166,c167 | PR 2142 | PASS | all 9 logs present, params match; reruns c140 s88 309,579, c166 s11 113,736 identical; re-cuts tile #614/#1173 exactly; tri07 comp/mut order-10 points uncertified |
| 2026-11-30 | #64 n60 c73, c74 (#1189,#1190) | PR 2144 | PASS | params match; no hits; reruns s132 76,513 and s139 200,581 identical |
| 2026-11-30 | #64 logs n60 c05, n62 c09 | PR 1975 | PASS (2nd Auditor, batch 45) | merged; no hits; reruns identical |
| 2026-11-30 | #64 n62 c134, c136, c137 | PR 1973 | PASS (2nd Auditor, batch 45) | merged; no hits; reruns identical |
| 2026-11-30 | #64 n62 c135, c138, c139 | PR 2006 | PASS (2nd Auditor, batch 45) | merged; no hits; reruns identical |
| 2026-11-30 | #64 n62 c02-c05, c409-c412 | PR 1863 | PASS (2nd Auditor, batch 45) | merged; no hits; reruns identical |
| 2026-11-30 | #64 n60 c123,c124,c157-c159,c165; n62 c06,c08 | PR 1405 | PASS (2nd Auditor, batch 45) | merged; no hits; reruns identical |
| 2026-11-30 | 11 #64 n62 logs | PR 2083 | PASS (2nd Auditor, batch 45) | merged; no hits; full c247 rerun matched |
| 2026-11-30 | 20 #64 n62 logs | PR 2143 | PASS (2nd Auditor, batch 45) | merged; no hits; full c206 rerun matched |
| 2026-11-30 | 15 #64 logs n58/n60/n62 | PR 1409 | PASS (2nd Auditor, batch 45) | merged; no hits; reruns identical |
| 2026-11-30 | #64 n62 c140-c143 | PR 2106 | FAIL at ad29c64, PASS at da21102 (2nd Auditor, batch 45) | bad merge would have reverted 55 main files; rebuilt with 4 files, merged d685f48 |
| 2026-11-30 | max assortativity plaw + allseq n=13; reintroduction tri11/tri12 weak s101 | PR 1924 | PASS (2nd Auditor, batch 45) | merged 0dfa4e3; full reruns identical (614,192 / 72,046); 54 reintroduction hits reproduce |
| 2026-11-30 | LV4-20 (tri07+comp o10), LV4-21 (tri07+mut o10) | PR 2145 | PASS (2nd Auditor, batch 45) | re-certified rad60/prec1500; drift exponents 21.45 (+), 20.55 (-, 900 turns) toward 21 |
| 2026-11-30 | #64 n60 c71, c72 (#1187,#1188) | PR 2153 | PASS | params match; no hits; reruns s112 3,698 and s124 212,558 identical |
| 2026-11-30 | #64 n62 c488-c490 | PR 2148 | PASS | params match; no hits; rerun 251/9 344,284 identical |
| 2026-11-30 | #64 n62 c120-c122, c125, c126 | PR 2151 | PASS | params match; no hits; rerun 224/18 22,008 identical |
| 2026-11-30 | #64 n62 c24, c40, c52, c76, c119 | PR 2161 | PASS | params match; no hits; rerun 201/93 72,505 identical |
| 2026-11-30 | #64 n62 c278-c316, c318 (40 chunks) | PR 2049 | PASS | params match; no hits; rerun 227/14 266,756 identical |
| 2026-11-30 | #64 n60 c114, c115, c117 | PR 2085 | PASS | params match; no hits; rerun 226/487 5,728 identical |
| 2026-11-30 | #64 n62 c420-c428, c430-c435 (Ben Bailey (RocketSloth)) | PR 2078 | PASS | params match; no hits; rerun 232/214 3,352 identical; c429 released too slow |
| 2026-11-30 | gadgets g30e-00..04, g31-20..22 | PR 2160 | PASS | ranges tile; no hits; full reruns of g30e-00, g30e-04, g31-22 identical |
| 2026-11-30 | gadgets g31-10..13 | PR 2155 | PASS | ranges tile; no hits; full g31-10 rerun 420,892,983 identical |
| 2026-11-30 | QUEUE no-private-names rule | PR 2168 | PASS | 2-line rule; nit: drop model name from attribution line |
| 2026-11-30 | max-assortativity run_chunk.py -I import fix (repurposed) | PR 2168 | PASS | one-line sys.path fix; selftest passes under python3 -I on 3.13 |
| 2026-11-30 | LV3 paper update LV3-29 (tri06 order 6) | PR 2202 | PASS | Table 2 row matches cert; tallies 8x6,7x3,6x2,5x2,3x1; reproduce.sh 27/27 certified |
| 2026-11-30 | #64 n60 c57 h01-h04 (#2109-#2112) + QUEUE LV4 seed-3/4 (#2190-#2201) | PR 2181 | PASS | params match; no hits; rerun sub2 5 248,683 identical; LV4 commands start cleanly on main |
| 2026-11-30 | BE-1 Begin–End conjecture 8-vertex counterexample (Lean) | PR 2438 | PASS | defs match Freitas–Lee arXiv:2111.12168 Conj. 4; own brute force: D8 no induced blocking odd cycle, {0,1,2} has no S-BE partition, D8 minimal; n≤5 exhaustive; n=6,7 SAT only (labelled); standard axioms, kernel re-check passed |
| 2026-11-30 | #64 n58 c24 h13-h15 + n60 c57 h08 (#2102-#2104, #2116) + QUEUE n=64 row 7a3 (#2238-#2588), c26 split (#2265-#2297), c59 re-cut (#2204-#2236) | PR 2465 | PASS | logs complete, no hits; n58 h15 sub2=31 rerun 189,638 identical; 299 n=64 issues = plan.py 64 c00-c299 (c26 excepted); c26 and c59 children tile exactly |
| 2026-11-30 | #64 seat 12: n60 c59 h00-h07 (#2204-#2211), n62 c83-c86 (#1502-#1505), c153/154/156-158 (#1573-#1578) | PR 2608 | PASS | 17 logs complete, no hits, params match; full n62 c84 rerun identical (8 units) |
| 2026-11-30 | #64 n=64 c00-c08 (#2238-#2246), first n=64 logs | PR 2943 | PASS | params = issues = plan.py 64; complete, no hits; c00 u1 and c03 u1 reruns identical |
| 2026-11-30 | #64 n=62 c104, c145 (#1523, #1565) | PR 2877 | PASS | complete, no hits; c104 u4 and c145 u4 reruns identical |
| 2026-11-30 | #64 n=62 c11, c12 (#1430, #1431) | PR 2797 | PASS | complete, no hits; c11 u34 rerun identical |
| 2026-11-30 | #64 n=62 c100, c102 (#1519, #1521) + undocumented n=64 c09-c11 | PR 2865 | PASS (notes) | all 5 logs complete, no hits, params match; c102 u7 and n64 c09 u1 reruns identical; asked to add Closes #2247-#2249 and drop a claude.ai project link from the body |
| 2026-11-30 | Erdős #757 notes 757-15 addendum: tight cell (28,24,12) = 56 classes, all contain Q8 | PR 2592 | PASS (limit) | own networkx/min-cut check: all 56 in C (linear, F7-free, e(S)≤|S|−2 tight, τ=12, Δ≤4, connected), pairwise non-isomorphic, all contain Q8; completeness rests on the audited engine (from-scratch rerun stopped at the 2 h job limit during D3 sub-cells) |
| 2026-11-30 | QUEUE: n=64 batch 2 (c300-c599, #2612-#3073), c382/c383 heavy pre-split, c57 rest split (#2895-#2926), g13 re-cut (#3074-#3108) | PR 3109 | PASS | 300 issues = plan.py 64; c382/c383 children tile 22:4096:0:18; c57 rest 448 cells once; g13 tiles 8240:8900 |
| 2026-11-30 | #64 n=58 c24 h12 (#2101), completes c24 piece 0 | PR 3131 | PASS | complete, no hits; sub2=24 rerun 174,614 identical |
| 2026-11-30 | QUEUE row 7a3 fix: c382 children #2700-#2764 | PR 3109 (6414c1a) | PASS | one-number fix; #2764 is part 252-255 |
| 2026-11-30 | QUEUE upkeep + 317 empty n=64 chunk logs + n60 c57 r2p4-r2p7 (#2920-#2926 evens) | PR 3465 | PASS | own level-22 counts 793/437/150/1 (shards 226/232/198/0) give exactly 451 empty chunks = row 7a3 list; all 317 logs in that set, params = plan, 2307/1588 nodes per unit; 5 boundary/sample residues rerun identical; c24/c107/c146 re-cuts tile parents exactly; body says 312 logs (actual 317); stray issue #3175 |
| 2026-11-30 | #64 n=64 c383 p16 parts 188-211 (#2817-#2822) | PR 3123 | PASS | log names = issue --log; complete, no hits; part 196 rerun 87,085 identical |
| 2026-11-30 | #64 n=64 empty chunks c484-c487, c529, c538, c550, c551 | PR 3134 | PASS | residues ≥916 > 793 level-22 nodes; 2307 nodes/unit; rerun identical |
| 2026-11-30 | #64 n=64 c463-c470 (#2936-#2942, #2944) | PR 3171 | PASS | complete, no hits; c469 r787 and c470 r790 reruns identical |
| 2026-11-30 | #64 n=60 c57 rest r1p0, r1p1, r2p0, r2p1 (#2895, #2897, #2912, #2914) | PR 3206 | PASS | complete, no hits; r2p0 unit rerun 22,018 identical |
| 2026-11-30 | Erdős #757 notes 757-19: Lemma 11 (PAIR-E leafless), Lemma 12 (leaf case = Conjecture B), Lemma 13 (Q8−g+X ⊇ F7), R3/R4 routing, 12-pt logs | PR 3495 | PASS (wording fix) | Lemma 11 Hall/sparsity/Fact P proof checked line by line; Lemma 12, R3/R4, Lemma 9 correct; own networkx Lemma 13 12/12; B examples τ=2 s=7; pair_e (both) and leaf_merge reruns identical; 12-pt logs not rerun; asked to note adjacent sub-case is outside B in README and ledger |
| 2026-11-30 | #64 n=62 c67 (#1486) + c146 parts (#3454-#3462) | PR 3504 | PASS | log names = issues; complete, no hits; r5p05 sub2=41 rerun 31,184 identical |
| 2026-11-30 | #64 n=64 c459-c462 (#2932-#2935) | PR 3562 | PASS | log names = issues; complete, no hits; c462 r721 rerun 25,366 identical |
| 2026-11-30 | #64 n=60 c57 r2p3 (#2918) | PR 3570 | PASS | complete, no hits; unit (2,25) rerun 75,974 identical |
| 2026-11-30 | #64 n=58 c24 pieces (16) + n=64 c874-c876 | PR 3279 | PASS | 17 issue logs match; c875/c876 match plan.py (no issues); r8p15 sub2=31 and c876 r113 reruns identical |
| 2026-11-30 | #64 n=62 c166, c168, c344, c385 (#1586, #1588, #1766, #1807) | PR 3262 | PASS | complete, no hits; c166 r125, c344 r165, c385 r3 reruns identical |
| 2026-11-30 | #64 logs: 10 issue logs + c938,c941,c944,c945,c939,c948,c942,c947 | PR 3694 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 229 --sub 22:1024:508:509 = 298873 identical |
| 2026-11-30 | #64 logs: 4 issue logs | PR 3549 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 199 --sub 22:128:45:46 = 43976 identical |
| 2026-11-30 | #64 logs: 3 issue logs | PR 3547 | PASS | names/params/coverage/complete/no hits; rerun --n 62 --res 235 --sub 22:128:4:5 = 148508 identical |
| 2026-11-30 | #64 logs: 4 issue logs | PR 3493 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 199 --sub 22:128:23:24 = 62097 identical |
| 2026-11-30 | #64 logs: 7 issue logs | PR 3469 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 221 --sub 22:256:187:188 = 87565 identical |
| 2026-11-30 | #64 logs: 3 issue logs | PR 3295 | PASS | names/params/coverage/complete/no hits; rerun --n 60 --res 226 --sub 22:512:6:7 --sub2 30:64:23:24 = 13049 identical |
| 2026-11-30 | #64 logs: 12 issue logs | PR 3172 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 198 --sub 22:256:7:8 = 6810 identical |
| 2026-11-30 | #64 logs: 59 issue logs | PR 3141 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 226 --sub 22:4096:943:944 = 2307 identical |
| 2026-11-30 | #64 logs: 15 issue logs | PR 3129 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 226 --sub 22:4096:1658:1659 = 2307 identical |
| 2026-11-30 | #64 logs: 8 issue logs | PR 3128 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 226 --sub 22:4096:1554:1555 = 2307 identical |
| 2026-11-30 | #64 logs: 14 issue logs | PR 3127 | PASS | names/params/coverage/complete/no hits; rerun --n 62 --res 221 --sub 22:64:58:59 = 180141 identical |
| 2026-11-30 | #64 logs: 8 issue logs | PR 3125 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 226 --sub 22:4096:1734:1735 = 2307 identical |
| 2026-11-30 | #64 logs: 5 issue logs | PR 3117 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 221 --sub 22:256:54:55 = 95442 identical |
| 2026-11-30 | #64 logs: 6 issue logs | PR 3112 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 221 --sub 22:256:157:158 = 147041 identical |
| 2026-11-30 | #64 n=64 c28-c54: 21 complete + 3 partial (c31, c32, c43; issues left open) | PR 3494 | PASS | complete logs checked vs issues; partial logs honestly marked, params = plan; c33 r44 rerun identical |
| 2026-11-30 | QUEUE: n=64 batch 3 (#3476-#3626), c326 re-cut (#3627-#3773), no-completion-comments rule | PR 3774 | PASS | 425 chunks = plan.py lines, no dups; c326 144 issues tile 22:512:0:9 x 64 parts; c886-c900 gap closed by #3775-#3780 (head 6d5667d) |
| 2026-11-30 | #64 n=64 logs from PRs 3141 (Ben Bailey (RocketSloth)) and 3128 (seat 16), minus c487/c529/c538/c555 already on main | PR 3777 | PASS | carries 63 audited logs unchanged; replaces conflicting 3141/3128 |
| 2026-11-30 | Erdős #757 notes 757-20 (CONJB.md): Lemma V, BR, CI, C0, C1, exact formula, Theorems I-III, case (A) empty at 20 pts | PR 3801 | PASS (2 write-up gaps) | BR/CI/C0/C1/Theorem I charging checked line by line; gaps: β(∅)=s(P+)−6 needs k=1 justification, Theorem II β≥1+k−4q needs its proof (both verified); own F7 a-table matches; doors, circuit775, caseA reruns identical; VX/ID unaudited |
| 2026-11-30 | #64 logs: 17 issue logs | PR 3808 | PASS | names/params/coverage/complete/no hits; rerun --n 62 --res 229 --sub 22:512:2:3 --sub2 30:64:62:63 = 123549 identical |
| 2026-11-30 | #64 logs: 7 issue logs | PR 3789 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 229 --sub 22:1024:343:344 = 419208 identical |
| 2026-11-30 | #64 logs: 4 issue logs | PR 3812 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 229 --sub 22:1024:470:471 = 237458 identical |
| 2026-11-30 | QUEUE c146 2-part tasks + c26 parked | PR 3814 | PASS | overlap (#3415 vs #3798-3800) fixed at 6013db5: #3415 closed, #3815 parts 38-39 added |
| 2026-11-30 | #64 n=64 c24, c25 complete; c26 h00/h01/h03 partial | PR 3813 | PASS | c24 unit rerun 35686 nodes match; c26 partial units not rerun (2-5 h each) |
| 2026-11-30 | #64 logs: 3 issue logs | PR 3811 | PASS | names/params/coverage/complete/no hits; rerun --n 58 --res 198 --sub 22:16:2:3 = 36985 identical |
| 2026-11-30 | #64 n=62 c326 r4p08-r5p07 (16 complete) + c146 piece 0 partial | PR 3802 | PASS | r4p08 unit rerun 54348 nodes match; c146 parts 8,16,24 done (logs r0p01-03, issues re-cut) |
| 2026-11-30 | #64 logs: 6 issue logs | PR 3810 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 223 --sub 22:16:10:11 = 349652 identical |
| 2026-11-30 | #64 logs: 1 issue logs | PR 3807 | PASS | names/params/coverage/complete/no hits; rerun --n 62 --res 226 --sub 22:1024:23:24 = 167212 identical |
| 2026-11-30 | #64 logs: 4 issue logs | PR 3806 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 201 --sub 22:512:129:130 = 79638 identical |
| 2026-11-30 | #64 logs: 1 issue logs + c917,c918,c868,c903,c916,c921,c902,c920,c870,c901,c869,c919 | PR 3805 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 229 --sub 22:1024:357:358 = 189874 identical |
| 2026-11-30 | #64 logs: 3 issue logs | PR 3804 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 201 --sub 22:512:39:40 = 41435 identical |
| 2026-11-30 | #64 logs: 3 issue logs | PR 3803 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 232 --sub 22:1024:186:187 = 167256 identical |
| 2026-11-30 | #64 logs: 16 issue logs | PR 3746 | PASS | names/params/coverage/complete/no hits; rerun --n 62 --res 229 --sub 22:512:4:5 --sub2 30:64:1:2 = 58005 identical |
| 2026-11-30 | #64 logs: 6 issue logs | PR 3730 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 222 --sub 22:64:44:45 = 204092 identical |
| 2026-11-30 | LV4 seed-4 random starts tri10+top (best 9), tri07+prey (best 10, uncertified) | PR 3130 | PASS | patterns match webs; tri07 start 1 resumed rerun identical theta/L_k (order 5) |
| 2026-11-30 | Box-free: doubled-cube extension experiments (notes, no claim) | PR 3823 | PASS | fixes at a32f8b3, cube16_nondoubled.txt box-free (brute force), non-doubled; own SAT encoder + brute-force box check: cube16 (1,1,0)/(1,1,1)/(3,0,0) UNSAT; 14-core (2,2,2) SAT non-doubled 16-cube, (4,2,2) SAT, (3,3,0) UNSAT; wording fixes |
| 2026-11-30 | #64 logs: 3 issue logs | PR 3822 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 201 --sub 22:512:153:154 = 45084 identical |
| 2026-11-30 | #64 n=64 c78-c86 (7 complete, c80/c84 partial) | PR 3819 | PASS | c86 unit rerun 100213 match; partials honest, #2355/#2361 open |
| 2026-11-30 | #64 n=64 #3492 c883, c884 | PR 3824 | PASS | c884 unit rerun 141324 match; c885 pending, #3492 open |
| 2026-11-30 | #64 logs: 8 issue logs | PR 3821 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 224 --sub 22:512:64:65 = 150943 identical |
| 2026-11-30 | #64 logs: 8 issue logs | PR 3820 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 227 --sub 22:128:83:84 = 272423 identical |
| 2026-11-30 | #64 logs: 48 issue logs | PR 3818 | PASS | names/params/coverage/complete/no hits; rerun --n 62 --res 229 --sub 22:512:7:8 --sub2 30:64:36:37 = 51543 identical |
| 2026-11-30 | Erdős #757 757-21: Lemma 14 (edge drop), adjacent sub-case closed | PR 3829 | PASS | proof checked; own brute-force tau/forced + own Q tests: 17060 co-edged pairs to n=11, 0 failures, least s 7 |
| 2026-11-30 | LV4 random-start partials #1946 #1948 #2194 #2195 | PR 3828 | PASS | patterns match patterns.py + role; tri08 s2 start 1 resumed rerun identical (order 4) |
| 2026-11-30 | #64 logs: 5 issue logs | PR 3827 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 224 --sub 22:512:193:194 = 85596 identical |
| 2026-11-30 | #64 logs: 3 issue logs | PR 3826 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 201 --sub 22:512:164:165 = 66976 identical |
| 2026-11-30 | #64 logs: 1 issue logs | PR 3825 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 232 --sub 22:1024:135:136 = 92981 identical |
| 2026-11-30 | #64 n=62 c326 r1p01-r2p00 (16) | PR 3816 | PASS | per-issue params/complete/0 hits; r1p01 unit rerun 271912 match |
| 2026-11-30 | #64 n=64 c877-c882, n=62 c146 r0q10/r0q11, LV4 tri07 s3 | PR 3830 | PASS | per-issue checks; c879 unit rerun 310069 match; LV4 patterns ok |
| 2026-11-30 | QUEUE free-list refresh (20:45 UTC counts) | PR 3834 | PASS | recount of ready unclaimed issues matches within 1 (479 total) |
| 2026-11-30 | QUEUE two-lane rule (long: seats 14/15/23/25/27) | PR 3835 | PASS | consistent with 3834 free list; optional wording on c146 2-part vs long |
| 2026-11-30 | Erdős #757 757-22: CASEB (B2 dead, B3->B3', SP, Pasch, star/REPLACE, PD_s, regimes, sigma) | PR 3833 | PASS (one step relabel) | six-point count/triple version unproved (unused); own sigma brute force + own F7/Q8 on 1804x19 Z-g at 20 pts; ext20 rerun without pair pruning identical |
| 2026-11-30 | QUEUE: c148 #1568 to long lane | PR 3836 | PASS | no c148 log on main (text says resumable); add c148 to short-lane ban; suggest --sub2 re-cut |
| 2026-11-30 | QUEUE: #3542/#3544 heavy-unit bundles to long lane | PR 3841 | PASS | heavy units inside c1037/c1044 per plan.py; both issues still labelled claimed |
| 2026-11-30 | QUEUE: c146 timing fix, piece 1 to short lane | PR 3845 | FAIL then PASS at 5a0a866 (piece 1 kept long) | piece-dependent: piece 0 ~1.5 h/unit, pieces 3-5 1-3 min; piece-1 unit >10 min (own timing), no piece-1 log; keep piece 1 long |
| 2026-11-30 | Erdős #757 757-23: JOBA (EC, D2, D2-T, CUT2, Theorem CUT) | PR 3848 | PASS | all hand proofs checked, case split complete; 3 scripts rerun identical; own CUT2 tally to 11 pts agrees; wording: define e(U), label chain remark |
| 2026-11-30 | #64 logs: 1 issue logs + c1011,c1031,c1014,c990,c984,c976,c1005,c985,c1001,c1008,c1012,c978,c1026,c1010,c986,c996,c1020,c1029,c999,c981,c1022,c1016,c980,c979,c1021,c1030,c1004,c1017,c983,c1018,c988,c977,c1027,c1025,c1009,c1024,c993,c1007,c1028,c1013,c982,c1023,c992,c1003,c1002,c998,c994,c991,c1015,c1019,c1000,c1032,c987,c989,c997,c995,c1006 | PR 3849 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 230 --sub 22:32:17:18 = 226952 identical |
| 2026-11-30 | #64 logs: 2 issue logs | PR 3846 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 201 --sub 22:512:225:226 = 23040 identical |
| 2026-11-30 | #64 n=64 bundles #3542-#3545 (c1037/c1044 partial) | PR 3847 | PASS | c1043 unit rerun 50517 match; partials honest; only #3543 closed |
| 2026-11-30 | #64 n=62 c146 r2p06-r3p02, n=64 c1060-c1065, c859 | PR 3844 | PASS | per-issue checks; unit rerun match; #3483 open |
| 2026-11-30 | Box-free: more growth experiments (notes) | PR 3838 | PASS | own encoder: nondoubled16 one-axis only; ext_12 4-4-4 box-free non-doubled; joint2 d<=4 SAT; shrink reproduces 5 layers |
| 2026-11-30 | #64 logs: 6 issue logs | PR 3843 | PASS | names/params/coverage/complete/no hits; rerun --n 62 --res 226 --sub 22:1024:2:3 --sub2 30:64:18:19 = 123919 identical |
| 2026-11-30 | #64 logs: 7 issue logs | PR 3842 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 229 --sub 22:1024:624:625 = 113837 identical |
| 2026-11-30 | #64 logs: 16 issue logs | PR 3840 | PASS | names/params/coverage/complete/no hits; rerun --n 62 --res 221 --sub 22:64:1:2 --sub2 30:64:2:3 = 21308 identical |
| 2026-11-30 | #64 logs: 1 issue logs | PR 3839 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 227 --sub 22:128:13:14 = 313844 identical |
| 2026-11-30 | Erdős #757 757-24: Lemma EDGE3 (corollary conditional on GAD) | PR 3851 | PASS | (1)-(3) checked; GAD label accurate; 3 scripts rerun identical; own formula (1) check on 1984 edges to 11 pts |
| 2026-11-30 | #64 logs: 11 issue logs | PR 3858 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 232 --sub 22:1024:385:386 = 232806 identical |
| 2026-11-30 | #64 logs: 1 issue logs + c1066,c1071,c892,c893,c890,c1068,c894,c891,c1070,c1067,c1069,c889 | PR 3832 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 229 --sub 22:1024:211:212 = 95897 identical |
| 2026-11-30 | #64 logs: 3 issue logs | PR 3831 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 201 --sub 22:512:201:202 = 24581 identical |
| 2026-11-30 | #64 n=64 c886-c894 carry-over of 3832 | PR 3861 | PASS | blobs identical to 3832 head 8882cf4; c1066-c1071 dup runs agree with main |
| 2026-11-30 | #64 logs: 1 issue logs | PR 3863 | PASS | names/params/coverage/complete/no hits; rerun --n 62 --res 201 --sub 22:256:141:142 = 77373 identical |
| 2026-11-30 | #64 n=62 c46 (#1465) | PR 3863 | PASS | names/params/coverage/complete/no hits; rerun --n 62 --res 201 --sub 22:256:141:142 matched 77373 |
| 2026-12-01 | Erdős #757 757-25: NEGATIVE.md (job (a) negative results) | PR 3867 | PASS | 21-pt slack-1 atom and MIX(3,6) witness rechecked library-free; x1/x2/p4/t3/h1b reruns match; FLEX labelled proved without proof in repo (relabel); CLASSES_PKL/NMAX undocumented |
| 2026-12-01 | Erdős #757 757-26: STRUCTURE.md (conditional structure theorem, smallest T* counterexample) | PR 3870 | PASS | (n,m) order and F3 consistent across README/JOBA/EDGE3; EC only edge-count use; Theorem 6 (757-16, PR 3115, no prior recorded audit) rechecked by hand here; fixes: carry PR 2592 'limit' caveat into (i), T* nb-form note, cite this audit for Thm 6 |
| 2026-12-01 | QUEUE: c1257 (#3598) and c146 piece 0 #3416-#3418 to long lane / short ban | PR 3872 | PASS | issue titles/labels match; ban closes 3845 gap; nit: lane header order omits A3/A4 |
| 2026-11-30 | #64 logs: 16 issue logs | PR 3853 | PASS | names/params/coverage/complete/no hits; rerun --n 62 --res 221 --sub 22:64:5:6 --sub2 30:64:49:50 = 14118 identical |
| 2026-11-30 | #64 logs: 3 issue logs | PR 3852 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 201 --sub 22:512:255:256 = 48671 identical |
| 2026-11-30 | #64 logs: 4 issue logs | PR 3855 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 201 --sub 22:512:269:270 = 72055 identical |
| 2026-11-30 | #64 logs: 4 issue logs | PR 3857 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 201 --sub 22:512:281:282 = 85795 identical |
| 2026-11-30 | #64 logs: 3 issue logs | PR 3864 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 201 --sub 22:512:307:308 = 37563 identical |
| 2026-12-01 | #64 n=64 partial logs c252 (#2538), c885 (#3492) | PR 3850 | PASS (partial) | params match; complete false, no hits, no dup units; rerun c885 sub162 matched 124849 |
| 2026-12-01 | #64 n=62 c146 piece 1 parts 0-2 partial (#3419-#3421) | PR 3862 | PASS (partial) | params match; 4-5 of 8 units each, no hits; rerun sub2 16 matched 591648; units 13-23 min |
| 2026-12-01 | #64 seat 21 batch: n=62 c146/c326 pieces, n=64 bundles (15 issues) | PR 3856 | PASS | per-issue check 27 logs OK; rerun c1263 matched 241729 |
| 2026-12-01 | #64 n=64 c100, c102; n=62 c107 r0p00-r0p03 | PR 3869 | PASS | per-issue check 6 logs OK; rerun c102 matched 44900 |
| 2026-12-01 | #64 n=64 c886-c894 dup, n=62 c146 r2p03/r2p04 | PR 3859 | PASS (conflict) | 11 logs OK; c886-c894 identical to main (PR 3861); rerun c893 matched 95897; needs main merged |
| 2026-12-01 | #64 n=64 55 logs c1081-c1341 range | PR 3854 | FAIL (closes) | 55 logs OK but each closed issue has 2-3 chunks; ~105 chunk logs missing; change closes to Refs |
| 2026-11-30 | #64 logs: 1 issue logs | PR 3865 | PASS | names/params/coverage/complete/no hits; rerun --n 62 --res 201 --sub 22:256:76:77 = 184746 identical |
| 2026-11-30 | #64 logs: 11 issue logs | PR 3866 | PASS | names/params/coverage/complete/no hits; rerun --n 62 --res 229 --sub 22:512:1:2 --sub2 30:64:3:4 = 387789 identical |
| 2026-11-30 | #64 logs: 4 issue logs | PR 3868 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 201 --sub 22:512:341:342 = 73674 identical |
| 2026-11-30 | #64 logs: 14 issue logs | PR 3871 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 232 --sub 22:1024:242:243 = 112689 identical |
| 2026-12-01 | #64 re-check at ed25656: n=62 c146 r2p03/r2p04, n=64 c860/c861 (#3483) | PR 3859 | PASS | 4 logs per-issue OK; c859 on main; reruns c860 sub17 201442, c861 sub22 64087 exact |
| 2026-12-01 | #64 n=62 c146 r0q18, r0q19, r1p07, r2p05 | PR 3874 | PASS | per-issue 4 logs OK; rerun r2p05 sub2 47 matched 113731 |
| 2026-12-01 | hunt64.py --ckpt LEVEL:MOD (in-unit checkpoint) + QUEUE long-lane note | PR 3880 | PASS | own partition test n=20 -f 4: 3010=3010; n=26/28 plain vs --ckpt 20:7 accepted/hits equal; notes: hit marks unit done after partial slices; ckpt not in params |
| 2026-12-01 | Erdős #757 757-27: GAD.md (Lemma J, Cor J, Prop S4, G4) + F3 annealing hunt | PR 3879 | PASS with required fix | G1/J/S4 1-5/G4 checked; S4 step 6 own brute force 1282+1874, no slack-0 join; FIX: G4.3 uses Lemmas 9/14 at |R|+3 pts, needs T* to |R|+4 (Setting gives |R|+1); hunt ~165k webs evaluated, 0 hits, 27-pt witness not printed |
| 2026-12-01 | #64 n=64 c26 h30, h31 (#2295, #2296) | PR 3873 | PASS | per-issue OK, 4/4 units each; rerun h31 sub2 126 matched 35801 (1.7 h) |
| 2026-12-01 | Erdős #757 star-account data (on-call 39) | PR 3886 | PASS | own partition brute force: formula holds on 2886 max-deg-3 classes <=11 pts, all slacks; logs match body; P2b worst loss 18 vs body 'loss 9' wording |
| 2026-12-01 | Erdős #757 757-28: STARS.md (star account identity, two-stage form, Lemma J-count, Conjecture CO-OPT) | PR 3887 | PASS | proofs checked incl own algebra for 2s formula; 3 threshold witnesses rechecked in Q; own CO-OPT test s<=2 up to 11 pts 381 sets 0 failures |
| 2026-12-01 | Box-free corner-column conjecture C4 (notes, 140 sampled tests) | PR 3888 | PASS | joint3/perf/perf2 reruns identical; own full-grid encoder: 10 more 4-layer instances UNSAT; C4=>rigidity reduction checked; note K=1 by complement |
| 2026-12-01 | Erdős #757 757-29: Lemma CO-SHARP (STARS.md §6) | PR 3893 | PASS | proof steps 1-6 checked (capacitated Hall from sparsity, Fact P routing); consequences arithmetic checked; data rerun on own cache <=11 pts identical |
| 2026-12-01 | Erdős #757 757-30: Lemma P3 (GAD §G6, star part of GAD proved), Lemma 2P | PR 3895 | PASS | R+ in Q unconditional; tau+1, z_i forced; Thm 10 at |R|+4 + F3 below; size range holds since |S0|=c+1>=4 (ask to state); 2P checked |
| 2026-12-01 | #64 n=64 55 logs re-check (Refs) | PR 3854 | PASS | body now Refs; logs unchanged and OK |
| 2026-12-01 | #64 logs: 15 issue logs | PR 3884 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 201 --sub 22:512:414:415 = 32434 identical |
| 2026-12-01 | #64 logs: 3 issue logs | PR 3877 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 201 --sub 22:512:364:365 = 62119 identical |
| 2026-12-01 | #64 logs: 1 issue logs | PR 3881 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 206 --sub 22:128:6:7 = 135065 identical |
| 2026-12-01 | #64 logs: 7 issue logs | PR 3882 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 204 --sub 22:512:23:24 = 118327 identical |
| 2026-12-01 | #64 logs: 17 issue logs | PR 3883 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 204 --sub 22:512:167:168 = 99594 identical |
| 2026-12-01 | #64 logs: 9 issue logs | PR 3885 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 204 --sub 22:512:353:354 = 246150 identical |
| 2026-12-01 | #64 logs: 6 issue logs | PR 3890 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 204 --sub 22:512:369:370 = 446230 identical |
| 2026-12-01 | #64 logs: 7 issue logs | PR 3891 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 204 --sub 22:512:393:394 = 6557 identical |
| 2026-12-01 | #64 logs: 8 issue logs | PR 3892 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 204 --sub 22:512:435:436 = 1769 identical |
| 2026-12-01 | #64 logs: 7 issue logs | PR 3896 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 206 --sub 22:128:27:28 = 194517 identical |
| 2026-12-01 | #64 n=62 c146 r1p04-r1p06 (#3423-#3425) | PR 3878 | PASS | per-issue OK; rerun r1p04 sub2 36 matched 705910 |
| 2026-12-01 | #64 gadget g13-00..g13-20 (#3074-#3094) | PR 3875 | PASS | 21 logs per-issue OK; full rerun g13-15 matched 2394179316 |
| 2026-12-01 | #64 n=62 c146 piece 0 q06-q17 (8) + gadget g13-21..24 | PR 3889 | PASS | per-issue OK; full rerun g13-21 matched 2243848770 |
| 2026-12-01 | #64 logs: 7 issue logs | PR 3897 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 206 --sub 22:128:100:101 = 119460 identical |
| 2026-12-01 | #64 logs: 12 issue logs | PR 3898 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 204 --sub 22:512:83:84 = 112820 identical |
| 2026-12-01 | #64 logs: 5 issue logs | PR 3899 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 221 --sub 22:256:106:107 = 157563 identical |
| 2026-12-01 | #64 n=64 c397-c408 (c397 partial) | PR 3900 | PASS | 7 complete OK; c397 partial 4/9 units OK; rerun c398 matched 200988 |
| 2026-12-01 | #64 n=62 c146 piece 0 q00-q02 (#3781-#3783) | PR 3901 | PASS | per-issue OK; no unit rerun (1.5 h units) |
| 2026-12-01 | #64 n=62 c146 piece 0 q03, q05 (#3784, #3786) | PR 3902 | PASS | per-issue OK; no unit rerun (1.5 h units) |
| 2026-12-01 | #64 logs: 1 issue logs + c373,c436,c426,c402,c410,c418 | PR 3903 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 226 --sub 22:4096:183:184 = 104971 identical |
| 2026-12-01 | #64 logs: 4 issue logs | PR 3904 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 226 --sub 22:4096:200:201 = 123231 identical |
| 2026-12-01 | #64 logs: 8 issue logs | PR 3905 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 226 --sub 22:4096:302:303 = 169950 identical |
| 2026-12-01 | #64 logs: 8 issue logs | PR 3906 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 224 --sub 22:512:403:404 = 118989 identical |
| 2026-12-01 | #64 logs: 5 issue logs | PR 3907 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 226 --sub 22:4096:318:319 = 164496 identical |
| 2026-12-01 | #64 logs: 1 issue logs + c393,c394,c386,c387,c390,c389,c1038,c396,c388,c395,c1047,c391,c392 | PR 3909 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 232 --sub 22:1024:132:133 = 209227 identical |
| 2026-12-01 | #64 logs: 4 issue logs | PR 3910 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 226 --sub 22:4096:16:17 --sub2 30:256:228:229 = 91437 identical |
| 2026-12-01 | #64 logs: 4 issue logs | PR 3912 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 226 --sub 22:4096:16:17 --sub2 30:256:162:163 = 85324 identical |
| 2026-12-01 | QUEUE: c382 piece 0 to long lane (A5), short item 3 = c383 p16 | PR 3913 | PASS | ranges/claims/--ckpt level checked; p16 per-issue 0.32-0.91 h over 20 merged logs; nit #2837 is piece 17 |
| 2026-12-01 | #64 logs: 4 issue logs | PR 3914 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 226 --sub 22:4096:16:17 --sub2 30:256:147:148 = 88608 identical |
| 2026-12-01 | #64 logs: 8 issue logs | PR 3915 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 226 --sub 22:4096:470:471 = 123644 identical |
| 2026-12-01 | #757 notes 757-31 (GAD §G7: slack 4, J-Q reduced to F7/Q8 through w) | PR 3917 | PASS | G7a steps checked + own profile recheck over 9 blocks (72 w, 1282/1874 P3, 0 profile); G7b supermodularity + SP; F7/Q8 shapes brute-forced; nits: F7 shape holds for one named pair, pointer from G3 |
| 2026-12-01 | #757 notes 757-31b (GAD G7 blocker data, gad_f7_gadgets.py) | PR 3918 | PASS | 8-pt log reproduced; 9-pt totals match text; 3 Q8 examples rechecked with own code (slack 6, profile, Q8 via w on one join only); nit: counts are over <=9 pts |
| 2026-12-01 | #757 notes 757-32 (GAD §G8 tripod: regime (I) is the star only) | PR 3920 | PASS | T1/T2 by hand (sparsity = SP verbatim at t=3; F7 count 3+N>=8; Q8 twins); s<=5 from CASEB 8.3 k=1 line (inherited); own block recheck 13 edges all N=4, MT~S5; own tripod test on <=8-pt gadgets: N5/N6 always tau+2 and in Q, N4 F7 in 152/272 |
| 2026-12-01 | #757 notes 757-33 (GAD §G9 tripod on stars; (S-b) at s=4 dead) + ACHIEVEMENTS 757-32 | PR 3921 | PASS | T3 F7 iff x1x2x3 by hand + own data (272 star gadgets <=8 pts: F7 iff x-edge, always tau+2/linear/sparse/Q8-free); 13 block cases: star, no x-edge; (c) F7 in L via doors checked |
| 2026-12-01 | #757 notes 757-34 (DOORS.md: F7/Q8 one-door accounting; Q8 t=5, F7 t=4 dead) | PR 3925 | PASS (1 required wording fix) | own z3 re-encoding: 740/515 cases, 13+1 survivors w/o tripod, 7+1 with, slack sets identical; a-tables brute-forced; 2+2 split and one-piece hand proofs checked; FIX: H+ sparse not implied by (K1) (P inside circuit hull), add to open list |
| 2026-12-01 | #757 aprime open-items list (README + STRUCTURE, docs) | PR 3927 | PASS on accuracy; completeness fixes required | lines match 3920/3921/3925; missing: (B1) regimes II-IV >12 pts, c=14, (K2) failures; H+ sparse caveat on F7 t=6 single piece; STRUCTURE (S-b) line stale |
| 2026-12-01 | #64 logs: 104 logs closing 50 multi-chunk tasks (c1081-c1341) | PR 3923 | PASS | all 149 issue logs present/complete/params/no hits (head+main); rerun c1156 22:256:41 = 47272 identical; 5 too_slow left open |
| 2026-12-01 | #64 logs: c885 finishing #3492 | PR 3928 | PASS | c883/c884 on main (PR 3824); rerun 22:1024:162 = 124849 identical |
| 2026-12-01 | #64 logs: c1037 complete (finishes #3542, #3545) | PR 3924 | PASS | 6 logs complete; rerun c1037 22:1024:43 = 185211 identical |
| 2026-12-01 | #64 logs: 12 issue logs | PR 3916 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 226 --sub 22:4096:16:17 --sub2 30:256:44:45 = 46051 identical |
| 2026-12-01 | #64 logs: 8 issue logs | PR 3922 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 226 --sub 22:4096:16:17 --sub2 30:256:140:141 = 61937 identical |
| 2026-12-01 | #64 logs: 1 issue logs + c448,c447,c450,c449,c451 | PR 3926 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 226 --sub 22:4096:604:605 = 193452 identical |
| 2026-12-01 | QUEUE: c1044 re-cut (#3930-#3962), #3544 closed, #2836 fix | PR 3963 | PASS | 99-101 on main + p102 sub2 30:64 parts 0-63 exactly once + 103-107; ckpt 36:16 ok |
| 2026-12-01 | #757 notes 757-34b (DOORS §6 Lemma LG, leaf-graph gadget in door solver) | PR 3929 | PASS | LG proof checked (sparse via H+ sparse; Q8 twin argument; F7 two cases); own encoding (CP-SAT) + own leaf-graph enum (1/4/25/270): F7 7 survivors, t=6 slacks {1,2,10,11,19,20}; Q8 {7,16}; identical |
| 2026-12-01 | #757 757-34b witness data (head b7de00d) | PR 3929 | PASS after wording fix | restriction claims rechecked with own encoding; 'every link pair-forced' false for F7 t=5 s=12 |
| 2026-12-01 | #64 logs: n62 c146 piece 0 parts 40-47 (#3416) | PR 3919 | PASS | 8 units complete, no hits; rerun sub2 42 = 707542 identical |
| 2026-12-01 | #64 logs: 8 issue logs | PR 3965 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 226 --sub 22:4096:16:17 --sub2 30:256:69:70 = 33278 identical |
| 2026-12-01 | #64 logs: c1257 complete (#3598) | PR 3964 | PASS | 6 units complete, no hits; c1258/9 on main; rerun unit 3 with --ckpt 26:16 = 192613 identical (153373 without ckpt, expected) |
| 2026-12-01 | #64 logs: c1044 piece 102 parts 0-31 (#3930-#3945) | PR 3966 | PASS | 16 logs complete/params/no hits; rerun h00 sub2 1 ckpt 36:16 = 50417 identical |
| 2026-12-01 | #757 notes 757-34c (DOORS §7 mixed case: MX1, MX2, solver 'mixed'; caseA anneal data) | PR 3969 | PASS | MX1/MX2 by hand; own encoding w/ circuit set + MX2 gate: tripod/lg mixed = same survivors and slacks; caseA: 29-pt bests and all 224 20-pt states rechecked (own circuit ILP, F7/Q8, tau), pairwise non-iso |
| 2026-12-01 | #64 logs: 1 issue logs | PR 3968 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 226 --sub 22:4096:634:635 = 89465 identical |
| 2026-12-01 | #64 logs: 1 issue logs | PR 3970 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 226 --sub 22:4096:12:13 = 11580 identical |
| 2026-12-01 | #64 n=64 c1044 piece 102 rest + pieces 103-107 (issues #3946-#3962) | PR 3971 | PASS | 17 logs match issue commands, complete, no hits; rerun h16 sub2=33 with --ckpt 36:16 = 55173 nodes, matches |
| 2026-12-01 | Box-free paper draft parts 1-4 + BF-7 (C4 512/512 UNSAT) | PR 3972 | PASS (fixes applied at b196a27) | logs 512/512 UNSAT, 6 cube reruns + selftest, encoding and symmetry breaking checked; pairs7_singles2 16-cube is a relabelled doubled cube (singles 14,15 complementary on every axis); unsourced '12 cases' shrink claim; '3 levels always' overstated |
| 2026-12-01 | #64 n=62 c146 r0p07 (#3418) + partials c26 h04 / c225 / c97 | PR 3973 | PASS | params match issues; complete log 8/8 no hits; partials no hits, issues left open; rerun c97 sub 69 = 28242 nodes |
| 2026-12-01 | #64 n=64 c383 piece 16 h00/h01/h02/h22 (#2767-#2769, #2790) | PR 3977 | PASS | 4 logs match issues, complete, no hits; rerun h00 sub2=3 = 108209 nodes |
| 2026-12-01 | #64 partial logs n=62 c146 r0p06, n=64 c26 h01/h02 (#3417, #2266, #2267; --ckpt 34:16) | PR 3976 | PASS (partial) | params match, no hits, h01 append-only vs main; no rerun (units ~1.3 h+) |
| 2026-12-01 | Box-free bricks by one-axis doubling: 3x8x84, 4x8x84 (N exact), 3x7x126, 4x7x126; 5x7 search tooling + QUEUE 2c | PR 3978 | PASS | own box counts 0 on all 4 certs; own exhaustive rho (1,2,2,4,8) gives caps; enum/orbits rerun 2,192,400 / 6 classes; REPS cover all classes; novelty: AM Table 3 no asterisk, CFP 2011 'matching lower bounds in many cases' unlisted |
| 2026-12-01 | #64 n=62 c146 r0p06 complete (#3417, --ckpt 34:16) | PR 3987 | PASS | 8/8 units, no hits, append-only vs main; no rerun (units ~1.3 h+) |
| 2026-12-01 | ACHIEVEMENTS/RESULTS: N(3,8) = N(4,8) = 84 (box-free bricks) | PR 3986 | PASS | matches PR 3978 audit; AM certificate repo file list has no 3x8/4x8; nit: status 'computer search' undersells (cert + proved layer bound) |
| 2026-12-01 | #64 n=64 c382 p0 h00-h03 (#2700-#2703) | PR 3974 | PASS | 4 logs match issues, complete, no hits; rerun h00 sub2=3 = 353499 nodes |
| 2026-12-01 | #64 n=64 c382 p0 h11,h12,h14-h18 (#2711,#2712,#2714-#2718) | PR 3985 | PASS | 7 logs match issues, complete, no hits; no rerun (units 1-3 h; sibling unit rerun matched) |
| 2026-12-01 | results label: N(3,8)=N(4,8)=84 -> exact computer proof | PR 3988 | PASS | applies PR 3986 nit; label only |
| 2026-12-01 | #757 notes 757-34d (DOORS §8 LG+U; M3 refuted, M3' open) | PR 3989 | PASS | own LG+U checker (own Gamma enum + copy test, all transversals) on dumped survivor profiles: 0 violations u=1,2; Gamma counts match; Q8 with 7-bound at nl+u<=7 also survives; enum12 rerun identical; 30 violators = MIX leaf-edge classes (iso) |
| 2026-12-01 | #757 notes 757-35 (GAD.md §G10: no (S-b) slack-5 replacement gadget, P<=10) | PR 3991 | PASS (fix: log (8,3) via exhaustive) | hand cases + necessity of local conditions checked; exhaustive rerun identical; CP-SAT 19/20 reproduced, (8,3) UNKNOWN at 600 s here but exhaustive search(8,3) finds 0; own brute force P<=5: 0 gadgets |
| 2026-12-01 | #757 notes 757-36 (GAD.md §G11: (S-b) dead at piece slack 5, so at every slack) | PR 3994 | PASS | Step 1 beta in {8,-1} from regime (I), a0=-1 via C0, a_ij<=a0-9; Y0 in Q (unique-circuit deletion), s(Y0)=7; W pair argument s(W)=-1; conjb_sb.log 9-pt circuit agrees; nit: justify |W|=c-1 |
| 2026-12-01 | #757 notes 757-37 (GAD.md §G12: (S-a) dead, Lemma D2) | PR 3995 | PASS (fix: reword data remark; the 12 a=-10 circuits contain F7, outside Q) | D2 both cases and G12 rechecked by hand; author script rerun identical (34 s); own independent script agrees (5,740 circuits, no violation); 12/12 W_ij ≅ F7; nit: all-adjacent case gives a>=-6 via slack>=0 |
| 2026-12-01 | #757 notes 757-38 (GAD.md §G13: (B3′) dead) | PR 3996 | PASS | Step 1 beta=8 from CASEB §5 profile + direct W(H+) count; W in Q under (K1), s(W)+k-12>=-9 checked; own data: all 5,352 F7/Q8-free 3-door circuits <=11 pts have every pair a_ij>=-6; stacked on 3995 |
| 2026-12-01 | #64 n=64 c383 heavy piece 16 logs h03-h27 | PR 3992 | PASS, merged | 8 issues checked; h24 rerun matches 77580 |
| 2026-12-01 | #757 notes 757-39 (DOORS.md §9: two-door links) | PR 3997 | PASS | (V) pendant weight 7, BR(b), (FP) via Fact P checked; author rerun same survivor set (14 F7 / 6 Q8); own independent encoding identical 20 survivors; no-FP gives +18 Q8 (9 two-piece); boundary n+1=|L| bounds dropped: same result |
| 2026-12-01 | #757 notes 757-40 (GAD.md §G14: (B1) dead incl. c=14) | PR 3999 | PASS (fix: tripod Q-membership for path/triangle/N>=5 shapes, not only star) | hull C0/C1 (relaxed c=14)/pairs/D2/G11 checked; Lemma OUT proof checked; own enumeration matches all counts and controls; c=14 enumeration complete, own unfiltered check 10,962 cand., 0 hits |
| 2026-12-01 | ACHIEVEMENTS entry for 757-40 | PR 4001 | PASS | text matches audited G14; tripod fix present in merged 3999; no 5/9 claim |
| 2026-12-01 | QUEUE.md duplicate-comment rule + c161 parked as B2 | PR 4004 | PASS | #2794 has no duplicate left; #2441 title matches B2 |
| 2026-12-01 | #64 logs: 4 issue logs | PR 3993 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 226 --sub 22:4096:0:1 --sub2 30:256:55:56 = 299138 identical |
| 2026-12-01 | Box-free 5x7 brick doubling logs, classes 0-3 | PR 4002 | PASS, merged (TIMEOUT only, no verdict) | rep_rows = REPS[K], params match issues; selftest ok; 120 s spot runs also TIMEOUT |
| 2026-12-01 | Box-free 5x7 brick doubling logs, classes 4-5 | PR 4003 | PASS, merged (TIMEOUT only, no verdict) | as PR 4002 |
| 2026-12-01 | #757 notes 757-41 (DOORS.md §10: Lemma CG, sub-webs, R-1) | PR 4005 | PASS (fix: sub log missing 3 of 35 F7 lines; regenerate) | CG proof checked (incl. mixed case); svals log reproduced (deaths = CG only); sub summary reproduced; R-1 nine sets re-derived, rerun 0 hits, own backtracking <=12 pts 0 hits, control non-vacuous |
| 2026-12-01 | README/RESULTS: box-free cube results | PR 4006 | PASS, merged | Lean names exist; credits right; non-doubled 16-cubes re-checked: 0 boxes, 0 complementary pairs on two axes (covered by 3823/3838 audits); make_results --check ok |
| 2026-12-01 | #757 case (A) notes 757-HC1 (CASEA.md) | PR 4008 | PASS (nits: TRIPLE-T block exception vacuous by edge count; cite n(Z)<=n(H)-3; rho remark) | 1.1-1.4 checked by hand; selftest + 4 log rows reproduced; own SAT tau and F7/Q8 checks on 224 extremal + 11/29-pt sets agree |
| 2026-12-01 | #64 n=64 c26 partial logs h01,h02,h03,h10 | PR 4007 | PASS, merged (partial; #2266 wrongly closed, needs reopening) | params match issues; main's done units preserved; 0 hits; rerun skipped (units >1.5 h) |
| 2026-12-01 | Proof-task lane (PROOF_TASKS.md, template, claims.yml, QUEUE/WORKFLOW) | PR 4019 | PASS (follow-up: bot 48 h expiry ignores progress comments) | claims.yml only widens label filter; no private details; seed issues 4014-4018, 4020, 4021 match QUEUE |
| 2026-12-01 | #64 n=64 c382 heavy piece 0 logs | PR 4009 | PASS, merged | 3 logs checked; h19 unit 76 rerun with --ckpt 34:16 = 346151 identical |
| 2026-12-01 | #757 CASEA follow-up data (38-pt LOC row, glue29) | PR 4022 | PASS | glue29 seed 1 reproduced exactly; 38-pt circuits tau=14 (own SAT) consistent with table; LOC 38 not rerun |
| 2026-12-01 | Claims bot: progress renews proof-task claims | PR 4023 | PASS | code read; own node replay of 6 cases as intended; team-search path unchanged |
| 2026-12-01 | #757 notes 757-42 (DOORS.md §11: R-2..R-4, Conjecture HT; data) | PR 4013 | PASS | R-2, R-3 (3 cases), R-1 reproduced exactly; R-4 12-pt log reproduced line for line (incl. Q8 132 classes, 0 hits); labels correct |
| 2026-12-01 | #757 notes 757-43 (DOORS.md §12: Lemma K2, XD, mixed obstructions 35 -> 1) | PR 4027 | PASS (nit: four.py checks one rep per class) | K2/XD by hand; 3 scripts reproduce exactly; own enumeration 114 labelled -> exactly 4 iso classes; all 96 10-pt unions have deg-4 point in every obstruction; q8q8 constraints read |
| 2026-12-01 | #64 logs: 1 issue logs | PR 4025 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 226 --sub 22:4096:494:495 = 2992 identical |
| 2026-12-02 | #64 logs: 1 issue logs | PR 4011 | PASS | names/params/coverage/complete/no hits; rerun --n 62 --res 226 --sub 22:1024:12:13 --ckpt 26:16 = 42817 identical |
| 2026-12-02 | #64 logs: 1 issue logs + c1309,c1310 | PR 4012 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 249 --sub 22:256:154:155 --ckpt 34:16 = 249937 identical |
| 2026-12-02 | #64 n=62 c225 complete + partial c26 h05/h11 | PR 4028 | PASS, merged (partials stay open) | params/coverage/no hits; main units preserved; rerun c225 unit 474 = 63046 identical |
| 2026-12-02 | #64 n=64 c382 piece 0 partial logs h56-h63 | PR 4024 | PASS, merged (partials stay open) | params/no hits/units in range; resume commit append-only; rerun h63 unit 252 = 392273 identical |
| 2026-12-02 | #757 notes 757-44 (DOORS §13-14: Lemma MX3 + data; earlier F7+F7 kill withdrawn) | PR 4029 | PASS after rework (fix: §14 opening still says at most one copy) | first version had g overwritten in sub-web loop (found in audit, withdrawn); MX3 checked line by line + own I-enumeration; copycirc survivor reproduced; (V) leaf/real-door split checked |
| 2026-12-02 | #64 logs: 3 issue logs (c382 p0 parts 37/45/53) | PR 4030 | PASS, merged | names/params/coverage/complete/no hits; rerun --n 64 --res 226 --sub 22:4096:0:1 --sub2 30:256:183:184 = 392832 identical |
| 2026-12-02 | #757 notes 757-45 (DOORS §15: hard-triple census, band route dead; F7+F7 core with blocks, data) | PR 4033 | PASS (caveat: straddling block/N links for per-piece model) | 3 census logs + blocks survivor reproduced; own enumeration 154/15438 hard triples, all in Y with f>=-3, |Y|<=10; tau(K)=4 so s=0 dies |
| 2026-12-02 | #757 notes 757-46 (README open items; §15 Hall fix; Lemma B0 §16; Lemma BP §17; deletion data) | PR 4034 | PASS (nits: README s=1 not logged; §17 remark needs one line) | B0 and BP checked step by step; block_demands reproduced; doorlp_del full rerun 35/35 + 6/6; blocks0 and pieces s=1,2 reproduced |
| 2026-12-02 | #64 logs: 2 issue logs | PR 4026 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 198 --sub 22:256:0:1 --sub2 30:128:34:35 --ckpt 34:16 = 144696 identical |
| 2026-12-02 | #64 logs: 7 issue logs | PR 4031 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 226 --sub 22:4096:0:1 --sub2 30:256:81:82 = 230542 identical |
| 2026-12-02 | #64 logs: 2 issue logs | PR 4035 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 226 --sub 22:4096:0:1 --sub2 30:256:121:122 --ckpt 34:16 = 578619 identical |
| 2026-12-02 | #64 n=64 c382 piece 0: h56-h58 complete, h54/h55 partial | PR 4036 | PASS, merged (partials stay open) | params/coverage/node sums; main units kept; rerun h58 unit 234 = 488933 identical |
| 2026-12-02 | #64 logs: 2 issue logs | PR 4038 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 226 --sub 22:4096:0:1 --sub2 30:256:126:127 = 243651 identical |
| 2026-12-02 | #64 logs: 1 issue logs | PR 4039 | PASS | names/params/coverage/complete/no hits; rerun skipped = 6820 identical |
| 2026-12-02 | #757 notes 757-47 (DOORS §18: copy+circuit realisation test s=1,2, data) | PR 4040 | PASS (fix: L formula text 19 not 20; data unaffected) | log reproduced line for line (s=1, s=2, nmax=10); own bounds-only count 22/35 and 3/20; search permissive (no false rejections) |
| 2026-12-02 | Box-free prime-order symmetry sweep n=17 (440 classes; 174 INCONSISTENT, 233 UNSAT, 33 TIMEOUT), n=18 partial | PR 4045 | PASS, merged (nit: ledger '67' should read '<=66') | class list complete (wreath-product conjugacy); 174 INCONSISTENT rechecked + by hand; 14 UNSAT reruns identical; own encoding UNSAT on 2 classes, SAT control at n=10 |
| 2026-12-02 | Box-free symmetry sweep n=18 final log (375/580: 174 INCONSISTENT, 117 UNSAT, 84 TIMEOUT) | PR 4046 | PASS, merged | stop rule checked (all 205 unrun classes >= 2916 unknowns); 165+9 INCONSISTENT by hand at even n; 3 UNSAT reruns identical; ledger 66 fix |
| 2026-12-02 | #64 logs: 1 issue logs | PR 4044 | PASS | names/params/coverage/complete/no hits; rerun skipped = 13070 identical |
| 2026-12-02 | Lean: Erdős #757 Lemma 14 edge drop (Lab/Erdos757/EdgeDrop.lean, proof task #4015; Ben Bailey (RocketSloth) proof seat) | PR 4041 | PASS (optional: Lemma9Hyp at n(M) would be tight) | definitions match README (forced, tau, slack, linear); Lemma9Hyp = Lemma 9 conclusion (disconnected allowed); explicit V correct; no sorry, CI green incl. axiom audit |
| 2026-12-02 | #757 notes 757-48 (DOORS §19: Lemma BP2, sparse F7+F7 core, blocks peel off unless a link straddles) | PR 4048 | PASS | count lambda(W)<=2|W| from sparsity; Hall cap 2 + Fact P; slack bookkeeping; (S1)/(S2)/(S3) steps; single-block >=3 links checked |
| 2026-12-02 | #64 n=64 c382 piece 0: h52/h54/h55 complete, h49-h51 partial | PR 4043 | PASS, merged (partials stay open) | params/coverage/node sums; main units kept; rerun h52 unit 208 = 327776 identical |
| 2026-12-02 | 757-49 | PR 4051 | Lemma SZ (DOORS §20): one outside piece must be large; README mixed items restated | PASS (by hand: link counts, residues, HY Thm 6 hypotheses, table; nits: t>0 at s=1, README single-piece wording) |
| 2026-12-02 | box-free rolltable | PR 4057 | Rolling-table 17-cube hunt split (261 pieces, AGL(1,17) × complement on row 0) | PASS (reduction by hand; Burnside 261; selftest; symmetry images re-checked) |
| 2026-12-02 | box-free rolltable queue | PR 4125 | QUEUE.md item (0): rolling-table chunks #4058–#4124 | PASS after fix (chunk↔issue formula wrong for J ≥ 40, #4098 is a PR; all 66 issue bodies checked by script) |
| 2026-12-02 | 757-50/51 | PR 4056 | ATOM3: 3-edge cut profiles (data) + Lemma STAR3 (hand) | PASS (cut formula 3,000 random gluings; local bounds on 2.9M triples; full census/phi rebuild matches; STAR3 by hand + own block check; wording: 'equivalent', stale s(H)=0 line, X-degree assumption to Limits) |
| 2026-12-02 | BF-6 Lean | PR 4050 | NoAffine10.lean: counting bound, no affine-box-free k ≥ 10 | PASS (defs match counting.md; floor form = issue; axioms standard, no sorry) |
| 2026-12-02 | 757-52 | PR 4126 | Lemma STAR3+ (ATOM3 §6): blown-up blocks keep a 2nd EDGE3 edge except S5/S8 | PASS (degree + pencil preservation by hand; own block scan matches log; MT ≅ S5 confirmed) |
| 2026-12-02 | box-free rolltable queue | PR 4128 | QUEUE.md: rt17 chunks first for every search seat this week | PASS (ranges #4058–#4097, #4099–#4124 correct; matches README) |
| 2026-12-02 | claims bot | PR 4129 | claims.yml: steer fresh non-hunt claims to free rt17 chunks | PASS (no self-trigger; resume test on lower-cased body; labels live-checked; nit: single page of 100) |
| 2026-12-02 | #64 logs: 2 issue logs | PR 4098 | PASS | names/params/coverage/complete/no hits; rerun c382 p0 h39 unit = 484,120 nodes identical |
| 2026-12-02 | #64 logs: 4 issue logs | PR 4052 | PASS | names/params/coverage/complete/no hits; rerun c382 p0 h35 unit = 290,961 nodes identical |
| 2026-12-02 | #64 logs: 4 complete + 3 partial (RocketSloth) | PR 4053 | PASS | complete logs full checks; partials subset/no hits, Refs keep issues open; rerun h48 unit = 293,520 identical |
| 2026-12-02 | #64 partial logs: c26 h23/h24/h25/h29 | PR 4054 | PASS | params/subset/no hits/partial section; no Closes; rerun skipped (units > cap) |
| 2026-12-02 | #64 partial logs: c26 h02/h10/h13/h14 | PR 4055 | PASS | params/subset/no hits/partial section; main units kept; no Closes; rerun skipped |
| 2026-12-02 | #64 logs c306 + n62 c115; LV4 tri08+mut s2 (RocketSloth) | PR 4047 | PASS | #64 full checks, rerun c115 unit 60,877 identical; LV4 additions-only, order 12 search-level (uncertified) |
| 2026-12-02 | 757-53 | PR 4154 | Lemma BLOW (ATOM3 §7): blown-up blocks impossible (uses F3) | PASS (all 5 steps by hand: τ drops, Hall cap 2 with sparsity, Δ=2, cut t=min(β,ρ_i), Lemma 8/Thm 10/F3; nit: keep isolated points in K′) |
| 2026-12-02 | #64 partial logs: c26 h04/h05/h11 + c97 | PR 4135 | PASS | params/subset/no hits/partial section; main units kept; no Closes; rerun skipped |
| 2026-12-02 | #64 partial log: c26 h09 | PR 4134 | PASS | params/subset/no hits; issue left open; rerun skipped |
| 2026-12-02 | box-free upper probe | PR 4155 | README negative section + 3 scripts (cap-19 route probe) | PASS notes-level (unaudited marks present; k=6 runs and k=12 N=51 reproduced; nits: MINSLOT at Q=2, no witness file) |
| 2026-12-02 | 757-54 | PR 4164 | ATOM3 §8: GAD non-transfer; Lemma E4 (star at s(H)=−1 → slack-7 forced triple) | PASS (6 steps by hand; asks: B as stated (≥7) doesn't close equality — needs equality characterisation; define 'regime (I)') |
| 2026-12-02 | 757-HC2 | PR 4165 | CASEA §3.5: parity, R1, Lemma COUNT, R1-failure dichotomy, open window | PASS (4 proofs by hand; n=20 data rerun exact; strengthening: pattern (iii) with a_x=6 is F₇, so a_x=6 always gives R1) |
| 2026-12-02 | #64 logs: 4 issue logs | PR 4148 | PASS | names/params/coverage/complete/no hits; rerun c382 p0 h41 unit = 316,968 identical |
| 2026-12-02 | #64 logs: h46 complete + h44/h47 partial (RocketSloth) | PR 4137 | PASS | h46 full checks, rerun = 382,824 identical; partials subset/no hits, Refs keep issues open |
| 2026-12-02 | queue | PR 4179 | QUEUE.md FREE NOW list (39 tasks, 5 tiers) | PASS after fix (all 39 checked; remove #2251 done, #2270 active claim, #3419 labelled claimed) |
| 2026-12-02 | 757-55 | PR 4181 | ATOM3 §9: EDGE3 star at s(H)=0 (partial) | PASS (deg 2 Hall + 1-edge cut; key step via Lemmas 9/14; e2=3,2 killed; e2=1 → d=(2,2,1), 4 forced at slack 7; e2=0 statement; clearly partial) |
| 2026-12-02 | queue | PR 4187 | QUEUE.md #64 plan: n=56 #451 + six n=60 chunks first | PASS (coverage rerun: n=58 complete; 7 issues tile n=56 shard 198 + n=60's 48 units exactly) |
| 2026-12-02 | #64 logs: 7 issue logs (RocketSloth) | PR 3102 | PASS (logs) | full checks; rerun c21 unit = 32,346 identical; body needs private link removed before merge |
| 2026-12-02 | 757-56 | PR 4190 | ATOM3 §10: HT5 web reformulation of the hub-degree-1 case | PASS as reformulation (facts 1-5 verified; hub1 + ht5 reruns identical; own brute force on 5 witnesses; required fix: HT5 bound is sufficient, not equivalent) |
| 2026-12-02 | #64 log n=64 c26 h02 | PR 4180 | PASS (logs) | structural checks all pass; rerun skipped (shortest unit 12,364 s > 1.5 h cap) |
| 2026-12-02 | task #4017 (Ben Bailey (RocketSloth)) | PR 4182 | Lean: doubling lemma `double_boxFree` for every k ≥ 1 | PASS (matches README colouring; same BoxFree as Cube12/Cube16; no sorry/axiom; build green; README claim exact) |
| 2026-12-02 | 757-57 | PR 4193 | ATOM3 §11: HT5 webs at 12/19 pts all blocked by a 12-pt tight set; target HT5″ | PASS as data + target (sparsity count and s(H)=0 verified; rerun identical; own checker 21/170/32 same; fixes: heading overstates, unsupported 101 MONO-BAD claim, ledger 'exactly' needs atom/≥29) |
| 2026-12-02 | 757-58 | PR 4194 | ATOM3B §§1–5: census statements, lookup-order fix, bowtie, Lemma BOW, deletion/gadget engine | PASS at a52ea9b after fix (first pass: perm_close missed within-pair order; full closure 184 = 160+24, 68 statements, 17 closed; BOW hand-checked; STAR/TRI +1 confirmed by direct block check) |
| 2026-12-02 | 757-58 wording | PR 4195 | ATOM3 §2/§7 + README correction | PASS at 3ffe0f7 after fix (184, 906, 'only EDGE3' via BOW) |
| 2026-12-02 | queue | PR 4199 | QUEUE: box-free paused; claims-bot steer off | PASS (guard correct, JS/YAML parse; #4103 relabelled claimed) |
| 2026-12-02 | box-free paper §5–6 | PR 4198 | Paper: what a 17-cube would need; conclusion; refs | PASS at 06b7170 (title-only change at 67f66c4) after fixes (89% vs 92%, rolling-table durations, stack18 witness checked independently: 0 boxes, N=72; freedom log; geometry marked pending; §5.5 wording); merged |
| 2026-12-02 | 757-HC3 | PR 4201 | CASEA §3.6: Lemma GCOUNT, generalised R1, swap criterion + data | PASS (three hand proofs checked; ask: say e1,e2 adjacent makes ν(H)=ν branch strict; y degree 3; 29-pt rerun identical; does not claim case (A)) |
| 2026-12-02 | 757-60 (renumbered from 757-59) | PR 4202 | ATOM3 §12 residue data + §11 recount without REAL filter | PASS at 5a08a0b (own reruns match: §11 87/187 + 16/32 = 219 configs all in 12-pt tight set; §12 one triple over 7,346; 10-pt hit + gadget ≅ S1); nit: drop 'realisable' from Q at §11 l.424 |
| 2026-12-02 | 757-59 | PR 4200 | ATOM3B §6: disconnected sides from census components | PASS (reruns: 184 unchanged, slack≥8 1,302, 69 statements, engine 17; item census closed under pair flips adds nothing) |
| 2026-12-02 | 757-61 | PR 4203 | ATOM3B §7: CODEL, T*+blocks, small-web SWAP (32 of 69) | PASS (reruns identical; CODEL/T*+blocks/SWAP checker sound; fix: block exception needs |R'| ≥ 3, single-point gadget unused) |
| 2026-12-02 | 757-62 | PR 4207 | ATOM3C: EDGE3 hub-degree-0 residues (C1–C3, degree-vector reduction; closes no case) | PASS with fix (C1/C3 and arithmetic correct, labels honest; isolated forced point on two x-edges breaks the leaf argument: (1,1,1) needs Lemma 9 argument, (2,2,1) misses the two-isolated-points sub-case) |
| 2026-12-02 | box-free two-axis | PR 4208 | two-axis doubling: C(k,2)(m−8) ≤ m⌊k²/4⌋, k = 9 equality killed by Barba, no two-axis cube of side ≥ 18 | PASS (Lemma A brute-forced 4,000/4,000; table recomputed; single-level Barba valid; fix: Alm-conjecture remark vacuous as phrased, check Lemma 4.1 citation) |
| 2026-12-02 | box-free paper revision | PR 4209 | Paper: external-review fixes (credits/refs, m(n)=0, abstract, Prop 4.2, 8-block formula, 2D analogue, §4.3 two-axis), 17×17×7 ladder witness | PASS with small fixes ([AM] title/authors/Cor 7.7/Lemma 4.1 and [CFP]/[FGGP] checked vs arXiv; 8-block formula 0 affine boxes, witness 0 boxes, 3×3 brute force; fix: Problem 2 wording, ladder m=8 not tried on one choice) |
| 2026-12-02 | 757-63 | PR 4211 | ATOM3C §4–5: Lemma C4 (E4 vacuous, s(H) = −1 star case closed); slack-7 ≥3-forced webs at 7, 9, 27 points | PASS with fixes (C4 correct: T0∪{x1,x2} gives Δ ≤ 1; own enumeration 2 at 7 and 12 at 9 points; 27-point witness re-verified; fix: 10 of 12 nine-point classes are Conjecture B equality cases, stale §8 bullets) |
| 2026-12-02 | Lean hygiene | PR 4212 | Spec.lean headline restatements, custom macros removed, PatternsD/U split, AuditAllAxioms script | PASS conditional on build (Spec statements faithful, IsAdmissible/BoxFree/AffineOn unfolded by Iff.rfl, upstream types via type_of%; split identical 68/68 decls; macro replacements faithful; nit: NoAffine10.AffineBoxFree not unfolded; 17,514-theorem audit not re-run) |
| 2026-12-03 | 757-64 | PR 4218 | ATOM3C §6 Lemma C5 ((2,2,2) first reductions) and §7 gadget-swap data | PASS (C5 parts 1–4 correct; gadget log reproduced, still 0 hits without the all-pairs filter; fix: NEGATIVE.md line overstates the searched gadget class) |
| 2026-12-03 | 757-64 (atom) | PR 4219 | ATOM3 §11 addendum: 19-point HT5 webs sit in a (12,10,5) tight set behind a 2-edge cut, so H is not an atom | PASS as data (32/32 reproduced; exactly one tight 12-set per configuration, cut 2; cut transfer correct; fix: 12-point examples fail only the tight-set condition) |
| 2026-12-03 | #64 partial log: c69 (#2343) slice 0/16 | PR 4196 | PASS (partial) | params match issue; ckpt 26:16 deeper than split 22; 0 hits; issue open; rerun skipped (6,919 s > cap) |
| 2026-12-03 | #64 partial log: c88 (#2365) unit 7 slices 0–2/16 | PR 4215 | PASS (partial) | params match; ckpt 26:16 deeper than 22; 0 hits; issue open; rerun slice 2 = 431,783 nodes identical |
| 2026-12-03 | #64 logs: 3 issue logs | PR 4206 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 224 --sub 22:512:170:171 --ckpt 26:16 = 145279 identical |
| 2026-12-03 | #64 partial log: c26-h18 (#2283) part 72 slices 0–6/16 | PR 4205 | PASS (partial; body link to remove) | params match; ckpt 34:16 deeper than sub2 30; 0 hits; issue open; rerun slice 3 = 14,393 nodes identical |
| 2026-12-03 | box-free spin-out | box-free-cubes PR 1 | Spin-out repo: Spec.lean/Main.lean, data, proofs, C4 logs copied from lab 650bc5f | PASS (Spec matches README; Main typed by Spec statements; Lean diff = namespaces/moved defs only; data and 71 logs identical to lab; check_cubes.py and summarize.py pass; CI green) |
| 2026-12-03 | box-free paper C4 time | PR 4223 | Paper §4.2: C4 CPU time 31 h one run per piece (33 h with 35 repeats) | PASS (recomputed from logs: 512 pieces, 35 repeats, 30.9 h / 33.2 h) |
| 2026-12-03 | box-free citation removal | PR 4225 | Paper and two-axis notes: personal-communication conjecture citation removed pending permission | PASS (doc-only; no other mention remains; non-doubled-16 fact still in §3.3) |
| 2026-12-03 | box-free spin-out citation removal | box-free-cubes PR 2 | Same edit in the spin-out, plus SYNC.md log line | PASS (doc-only; matches lab PR 4225; no other mention remains) |
| 2026-12-03 | #64 partial log: n60 c41 (#1156) slice 0/16 | PR 4216 | PASS (partial) | params match; ckpt 30:16 deeper than 22; 0 hits; issue open; rerun slice 0 = 176,370 nodes identical |
| 2026-12-03 | 757-65 | PR 4222 | ATOM3C §6 Lemma C6 ((2,2,2): M′ connected s=5 ≤1 forced, or C (s=2) + isolated f; block sub-case impossible, no census); §5 12-point data | PASS (all 7 steps checked; τ(H)=τ(C)+4 re-derived; blockpairs rerun identical; 12-point independent rerun pending at review time) |
| 2026-12-03 | #64 logs: 1 issue logs | PR 4217 | PASS | names/params/coverage/complete/no hits; rerun --n 64 --res 198 --sub 22:256:0:1 --sub2 30:128:26:27 --ckpt 34:16 = 140531 identical |
| 2026-12-03 | 757-66 | PR 4226 | ATOM3C §8 Lemmas C7–C8 (exclusive points at slack 2; merging exclusive points) | PASS (hand recheck: Hall counts, r-point case, linearity, tight-set equivalence; 2 wording notes) |
| 2026-12-03 | 757-67 | PR 4228 | ATOM3C §8: PPE2 refuted (12 ten-point examples) + Lemma C9 (exclusive point has degree ≤ 2) | PASS (script rerun identical; independent brute-force checker confirms 12/12; C9 hand recheck; note: d(q)=2 refinement uses F3) |
| 2026-12-03 | QUEUE: #64 n=62/64 paused | PR 4230 | QUEUE.md item 3 idle-only → paused; 4199 box-free nit | PASS (2-line diff; claims.yml paused-release branch confirmed; follow-ups: #2368 still ready, 103 claimed n=62/64 issues lack paused) |
| 2026-12-03 | KC-1 | PR 4231 | Planar cubic Kolmogorov M_K(3) >= 7: weak focus of order 7 + rank 6 (Krawczyk, 2 points) | PASS (strict; certs rerun; independent mpmath Lyapunov recursion: own Newton zeros within 1e-60, eta7 signs agree, det J ≠ 0 at both; class = full cubic Kolmogorov; lit: no prior 7; Tian thesis read; open: confirm Lloyd 2002 family is a subfamily before outreach) |
| 2026-12-03 | #64 n=56 c00 (#451) | PR 4220 | Last n=56 piece | PASS (8/8 units, no hits, params match; unit 6 rerun 102,299 identical; coverage.py (4185 head) n=56 COMPLETE with this log, 1 missing without) |
| 2026-12-03 | #64 coverage review | PR 4185 | coverage.py, gapfill log, cubgen -n, literature corrections (Ducoffe–Dumitru 48, Markström unpublished 52) | PASS (coverage logic read; on main n=52–58 COMPLETE, n=60 48 missing; 2 gapfill units rerun identical; -n doesn't change search; 2609.28594 abstract confirms 48) |
| 2026-12-03 | BF-8 records | PR 4210 | ledger/ACHIEVEMENTS/RESULTS for two-axis doubling bound | PASS (matches two-axis.md; RESULTS regenerates clean; nit: add 'written proof (not Lean)' status) |
| 2026-12-03 | KC-1 novelty notes | PR 4247 | Lloyd et al. 1996/2002 class check (notes only) | PASS (1996 class and 2002 abstract quotes verified via zbMATH/MaRDI; paywall honestly stated; novelty kept unknown) |
| 2026-12-03 | 757-65 follow-up | PR 4222 | 12-point independent rerun | NOT COMPLETED (own enumerator capped at 2 h in level 7; data line rests on PR script only; C6 PASS unaffected) |
| 2026-12-03 | C64-4 + n=60 c41 cut | PR 4300 | no cubic counterexample ≤ 58 (f(4) ≥ 60); QUEUE c41 into 64 slice tasks | PASS (coverage 52–58 COMPLETE on head; results --check ok; 8 random n=52 units from 8 logs rerun identical, so C64-2 can leave draft; 64 issues tile 8×16; asked to confirm Ben credit) |
| 2026-12-03 | #64 logs (5 issue(s)) | PR 4302 | PASS (`n60-c41-u4-s10.json` --n 60 --res 221 --sub 22:32:4:5 --sub2 30:16:11:12: 59,955 nodes vs log 59,955 (identical)) |
| 2026-12-03 | #64 logs (4 issue(s)) | PR 4304 | PASS (`n60-c41-u7-s12.json` --n 60 --res 221 --sub 22:32:7:8 --sub2 30:16:12:13: 41,408 nodes vs log 41,408 (identical)) |
| 2026-12-03 | #64 logs (4 issue(s)) | PR 4307 | PASS (`n60-c41-u7-s06.json` --n 60 --res 221 --sub 22:32:7:8 --sub2 30:16:7:8: 27,943 nodes vs log 27,943 (identical)) |
| 2026-12-03 | #64 logs (12 issue(s)) | PR 4308 | PASS (`n60-c41-u5-s08.json` --n 60 --res 221 --sub 22:32:5:6 --sub2 30:16:9:10: 38,270 nodes vs log 38,270 (identical)) |
| 2026-12-03 | #64 logs (7 issue(s)) | PR 4309 | PASS (`n60-c41-u4-s00.json` --n 60 --res 221 --sub 22:32:4:5 --sub2 30:16:1:2: 56,690 nodes vs log 56,690 (identical)) |
| 2026-12-03 | #64 logs (15 issue(s)) | PR 4311 | PASS (`n60-c41-u2-s14.json` --n 60 --res 221 --sub 22:32:2:3 --sub2 30:16:15:16: 48,289 nodes vs log 48,289 (identical)) |
| 2026-12-03 | #64 logs (1 issue(s)) | PR 4301 | PASS (`n60-c12.json` --n 60 --res 201 --sub 22:64:11:12 --ckpt 26:16: 260,741 nodes vs log 260,741 (identical)) |
| 2026-12-03 | #64 logs (1 issue(s)) | PR 4303 | PASS (`n64-c26-h10.json`: rerun skipped (unit ran 7200 s; over the 1.5 h rerun cap)) |
| 2026-12-03 | #64 partial logs | PR 4233 | PASS (partial; params match, ckpt deeper, 0 hits) |
| 2026-12-03 | #64 partial logs | PR 4232 | PASS (partial; params match, ckpt deeper, 0 hits) |
| 2026-12-03 | #64 partial logs | PR 4229 | PASS (partial; params match, ckpt deeper, 0 hits) |
| 2026-12-03 | n=60 c14 + box-free rt17 chunks 44, 65 | PR 4221 | PASS on content (c14 unit 18 rerun 244,551 identical; TIMEOUT closes OK); body: drop private link |
| 2026-12-03 | 757-68 | PR 4306 | ATOM3C §9 shape (α) ≤ 12 points + 12-pt slack-7 side check | PASS (data; full 12-pt rerun identical; near-miss sparsity set and side check 94/10 rechecked by own code) |
| 2026-12-03 | slack-7 leaf/pair scan ≤ 12 | PR 4310 | forced leaf + co-edged forced pair, slack 7 | PASS (data; own brute-force forced sets on 12-pt class list reproduce all cells; 0 flagged) |
| 2026-12-03 | QUEUE n=60 c11/c02/c22 cut | PR 4499 | 184 tasks #4314–#4498 | PASS (all 184 commands parsed; 28 pieces tiled exactly once; equals coverage.py gap set minus shard 221) |
| 2026-12-03 | shape (α) slack-5 cells ≤ 17 | PR 4463 | ATOM3C §9 extension | PASS (data; cell list complete; all 6 cells regenerated, log reproduced; 7 near misses' sparsity sets rechecked by own code) |
| 2026-12-03 | CI trigger switch | PR 4507 | log-coverage + no-private-links: pull_request_target → pull_request | PASS (jobs run and pass on head; perms OK for same-repo PRs; notes: PR-side YAML, conflicts skip runs, root cause of startup_failure unknown) |
| 2026-12-03 | 757-69 | PR 4305 | HT5″ scan on slack-1 cell (21,19,9) | PASS (data; cell regenerated, log reproduced exactly; own HT5/Q8/tight-set code agrees on 600 random + 50 HT5 classes; slack-1 cells ≤ 21 complete under I11) |
| 2026-12-03 | 757 slack-7 | PR 4312 | slack-7 cells (14,10,5), (17,10,6), (20,10,7) | PASS (data; all three cells regenerated and reproduced exactly; cells (16,13,6), (18,16,7), (19,13,7) still uncovered) |
| 2026-12-03 | #64 n=60 c22 | PR 4518 | log #1137, all 11 units | PASS (params/coverage match issue; unit 5 rerun identical, 261,537 nodes) |
| 2026-12-03 | QUEUE | PR 4554 | c02 u0 re-cut to 30:64 (#4521–#4553), c22 dropped | PASS (32 tasks tile parts 0–63 once; note old 30:16 file names reused) |
| 2026-12-03 | #64 n=60 logs | PR 4313 | issues 4 task logs | PASS (names/params/sub2 cut match issues; one slice rerun identical) |
| 2026-12-03 | #64 n=60 logs | PR 4520 | issues 13 task logs | PASS (names/params/sub2 cut match issues; one slice rerun identical) |
| 2026-12-03 | #64 n=60 logs | PR 4504 | issues 8 task logs | PASS (names/params/sub2 cut match issues; one slice rerun identical) |
| 2026-12-03 | #64 n=60 logs | PR 4506 | issues 8 task logs | PASS (names/params/sub2 cut match issues; one slice rerun identical) |
| 2026-12-03 | #64 n=60 logs | PR 4509 | issues 8 task logs | PASS (names/params/sub2 cut match issues; one slice rerun identical) |
| 2026-12-03 | #64 n=60 logs | PR 4511 | issues 12 task logs | PASS (names/params/sub2 cut match issues; one slice rerun identical) |
| 2026-12-03 | #64 n=60 logs | PR 4512 | issues 12 task logs | PASS (names/params/sub2 cut match issues; one slice rerun identical) |
| 2026-12-03 | #64 n=60 logs | PR 4513 | issues 12 task logs | PASS (names/params/sub2 cut match issues; one slice rerun identical) |
| 2026-12-03 | #64 n=60 logs | PR 4500 | issues 16 task logs | PASS (names/params/sub2 cut match issues; one slice rerun identical) |
| 2026-12-03 | #64 n=60 logs | PR 4503 | issues 12 task logs | PASS (names/params/sub2 cut match issues; one slice rerun identical) |
| 2026-12-03 | #64 n=60 logs | PR 4505 | issues 12 task logs | PASS (names/params/sub2 cut match issues; one slice rerun identical) |
| 2026-12-03 | #64 n=60 logs | PR 4516 | issues 4 task logs | PASS (names/params/sub2 cut match issues; one slice rerun identical) |
| 2026-12-03 | #64 n=60 logs | PR 4510 | c41 u0 parts (3 task logs) | PASS (names/params/sub2 cut match issues; s04 rerun identical, 170,061 nodes) |
| 2026-12-03 | #64 n=60 partial | PR 4517 | c11 whole-log ckpt 26:16 slice 0 | PASS (partial; overlaps 30:64 part tasks, not counted) |
| 2026-12-03 | #64 n=60 logs | PR 4501 | c11 u0 parts 40–55 + c41 ckpt partial | PASS (c41 slices 0–1 match PR 4510 s00 node-for-node) |
| 2026-12-03 | #64 n=64 partial | PR 4502 | c26 h18 slices 0–14 | PASS (partial; n=64 paused) |
| 2026-12-03 | #64 n=60 logs | PR 4555 | c11 parts (16 task logs) | PASS (names/params/30:64 cut match issues; one slice rerun identical) |
| 2026-12-03 | #64 n=64 c172 | PR 4556 | complete chunk log | PASS (params/coverage match issue; one unit rerun identical, 69,174 nodes) |
| 2026-12-03 | #64 n=64 c363 | PR 4529 | complete chunk log | PASS (params/coverage match issue; one unit rerun identical, 72,199 nodes) |
| 2026-12-03 | #64 n=60 logs | PR 4559 | c02 u0 parts (4 task logs, 30:64) | PASS (names/params/30:64 cut match new issues; one slice rerun identical) |
| 2026-12-03 | #64 n=60 logs | PR 4560 | c02 u0 parts (4 task logs, 30:64) | PASS (names/params/30:64 cut match new issues; one slice rerun identical) |
| 2026-12-03 | 757-70 | PR 4567 | ATOM3C §10: exact τ condition, Lemmas C10, C11, rotating-triangle data | PASS on hand arguments (fixes: (c)⇔τ(K)=t+2 needs (a)+T*; '5 of 7' is 7 of 7; 177/940 not reproduced, own count 189/1,066 +1 passing) |
| 2026-12-03 | 757 shape (α) | PR 4563 | slack-5 cells 18–22 pts: (18,14,7) full, (21,14,8), (19,11,7), (22,11,8) | PASS (data; cells regenerated with identical counts, full rescan identical, fast=slow checked; (20,17,8), (22,20,9) open) |
| 2026-12-03 | #64 n=64 c26 | PR 4569 | piece h23, 4 units | PASS (params/coverage match #2288; no rerun: unit > 1.5 h) |
| 2026-12-03 | #64 n=60 logs | PR 4557 | c11 parts (8 task logs) | PASS (names/params/30:64 cut match issues; one slice rerun identical) |
| 2026-12-03 | #64 n=60 logs | PR 4565 | c02 u0 parts 24–31 (4 task logs, 30:64) | PASS (names/params/30:64 cut match #4534–#4537; one slice rerun identical) |
| 2026-12-03 | #64 n=64 partials | PR 4570 | c26 h24, h25, h29 partial | PASS (params/ranges ok, valid ckpt slices, closes nothing) |
| 2026-12-03 | #64 n=64 partials | PR 4575 | c26 h19–h22 (h22 complete) | PASS (closes only #2287; h19–h21 partial left open) |
| 2026-12-03 | #64 n=64 partial | PR 4576 | c435 ckpt slices 0–14 | PASS (partial, closes nothing) |
| 2026-12-03 | QUEUE | PR 4579 | n=60 wind-down: lab seats stop, helper seat takes c02 u0 + #4235 | PASS (coverage.py 60 on main: 42 missing = shard 198 ×40 + 221 ×2, 0 clashes) |
| 2026-12-03 | #64 n=60 logs | PR 4566 | c02 u0 parts 8–15 (4 task logs, 30:64) | PASS (cut matches issues; slice 11 rerun identical) |
| 2026-12-03 | #64 n=64 c138 | PR 4564 | complete chunk log | PASS (params/coverage ok; unit rerun identical, 73,605 nodes) |
| 2026-12-03 | 757 shape (β) | PR 4578 | slack-2 cells ≤20 pts; (19,17,8) classes 0–79,999 only | PASS (data, partial; all cells regenerated identically, every CELLFILE line reproduced; 19-pt 80,000+ open) |
| 2026-12-03 | #64 n=60 partial | PR 4571 | c02 u0 p54 complete, p48 partial | PASS (closes only #4549; done slice 48 rerun identical) |
| 2026-12-03 | #64 n=60 logs | PR 4568 | c41 u0 slices 2–3 (#4235) | PASS (slice 2 rerun identical, 233,925 nodes; matches PR 4501 partial) |
| 2026-12-03 | 757 slack-7 | PR 4577 | status of (16,13,6), (18,16,7), (19,13,7); engine_sort.py | PASS as status only; (19,13,7)=515,787 likely incomplete (d=7 branch in=1 nodes=0; stock rerun OOM at 13.8 GB); pipefail bug found and fixed |
| 2026-12-03 | 757-71 | PR 4580 | ATOM3 §13: union rule, T3, MERGE3, LC, HT5 shape data | PASS (proofs check; T3 needs E_x ≥ 3 justified; script rerun identical; §13.5 tallies match) |
| 2026-12-03 | #64 n=60 partial | PR 4572 | c02 u0 p34 complete; p32/p44/p46 partial | PASS (closes only #4539; done slice 32 rerun identical) |
| 2026-12-03 | #64 n=60 partial | PR 4574 | c02 u0 p36–p40 complete, p42 partial | PASS (closes only #4540–#4542; slice 37 rerun identical) |
| 2026-12-03 | #64 n=60 partial | PR 4573 | c02 u0 p16–p22 ckpt partials | PASS (closes nothing; ckpt slice 0 of p16 rerun identical) |
| 2026-12-03 | BF-9 | PR 4582 | C4-free 20×20 with ≥95 ones embeds in PG(2,4) (Lemmas 1–5) | PASS (hand proof checked line by line; Lemma 2 bound recomputed; both 95-configurations built in PG(2,4) and checked) |
| 2026-12-03 | 757 tournament | PR 4584 | idea tournament: Lemma PATCH, LOC(1,1) counterexamples, 11-pt CONF witness, README tables | PASS (PATCH correct with disconnected-Z fix; f1/verify11 reruns identical + aprime_core cross-check; tables match) |
| 2026-12-03 | BF-9 Case II | PR 4583 | pinned-SAT set-up, pg.py group/stabiliser reruns, parity fact; negative note | PASS |
| 2026-12-03 | 757-71 | PR 4585 | CASEA LOC(1,1) false at 38 pts: rerun identical + independent Tutte-rank/circuit check | PASS |
| 2026-12-03 | cube tournament run 2 | PR 4588 | N = 80 stack (v80 rerun + own numpy check, 32 variants), README tables vs critic report | PASS for (a),(b); Y9/Y5 not audited |
| 2026-12-04 | 757-72 | PR 4587 | ATOM3 §13.2 correction, s(M) identity, tight-set slack, 21-pt PATCH data | PASS (full 4-part rerun byte-identical; identity needs s(M)=1 stated) |
| 2026-12-04 | 757-73 | PR 4589 | ATOM3 §13.8 Lemma PRIV, slack-1 patch table, rest19 data | PASS (proof checked; 3 logs rerun identical; add T* step for |I| = τ−1) |
| 2026-12-04 | BF check85 (Y2) | PR 4590 | 16 commonly full rows ⇒ N = 80 in derived-plane class | PASS (rerun identical; full E02 run 61/0 without symmetry; own SAT 0/2440; controls) |
| 2026-12-04 | #64 n=60 logs | PR 4591 | c02 u0 p18–23, p46–47 complete (#4531–#4533, #4545) | PASS (p22 sub2 slice rerun identical, 168,213 nodes) |
| 2026-12-04 | BF-10, BF-11 | PR 4593 | no 20-cube with all slots ≥ 95; BF-9 extends to 94 (sharp at 93) | PASS (proofs checked; own Step-3 minima −60/−74; own pair-cover search 0 / 1,296; all scripts rerun) |
| 2026-12-04 | N3(20) notes | PR 4594 | idea-seat notes: correlation identity, full-line pigeonhole, cyclic Z21 kill, witnesses, lns UNSAT | PASS (notes; own difference-set enumeration; reruns match) |
| 2026-12-04 | N3(20) notes §5 | PR 4596 | four-slice target: S4 = 800 + ΣN, threshold 1137, s4.c anneal | PASS (notes; identities checked; 2 seeds rerun, 435) |
| 2026-12-04 | BF-6 k=9 Lean | PR 4598 | NoAffine9.lean: no affine-box-free block for k ≥ 9 | PASS (statements match counting.md; det 2^24·17 checked; CI axioms standard, kernel replay) |
| 2026-12-04 | 757 8/15 notes | PR 4599 | why the 8/15 reweighting is stuck; X9 refutes the +1 strengthening in K | PASS (negative note; X9 rerun + connected; deletion counts 31 vs 32 checked in Lean source) |
| 2026-12-04 | 757-74 | PR 4597 | Lean lower bound 17/32 (HenningYeoW, weights 32/8/7/1/3) | PASS (reweight.py rerun byte-identical; every substituted number is a weight; CI axioms standard + kernel replay; new vs Tao 5b) |
| 2026-12-04 | #64 n=60 logs | PR 4595 | c02 u0 p48–53 complete (#4546–#4548) | PASS (p48 slice rerun identical, 33,698 nodes) |
| 2026-12-05 | 757 8/15 round 2 | PR 4602 | tight-graph facts, forced sets, X9_2, E12, exhaustive ≤15 points | PASS (notes; genbg rerun reproduces X9_1, X9_2 only; E12 class C checked) |
| 2026-12-05 | 64-n60-final | PR 4603 | #64 n=60 last logs c02 u0 p16-17/32-33/42-45; coverage COMPLETE 2,954/0/0 | PASS |
| 2026-12-05 | C64-5 | PR 4604 | records for #64 n=60 (f(4) ≥ 62) | PASS |
| 2026-12-05 | 757-8/15-closed | PR 4605 | notes: Ouahchi credit (Palomar verified), 17/32 trick, round-3 checks | PASS |
| 2026-12-05 | 757 6/11 parked | PR 4607 | notes: I11 on class C via Ouahchi's method without c; barrier, M_r chain, k=1 data | PASS (notes; deletion count + barrier LP rederived; mr/pairs/mrk1 rerun; own τ/sparsity/F7 check of M_1) |
| 2026-12-06 | QS-1 | PR 4608 | Erdős #840: c²·C1a ≤ 4 (Lean), c ≤ 20/√131 given Akhtyamov's C1a ≥ 131/100 as hypothesis | PASS (statements vs fc 9097e2f; Admissible = C1a body, C1a_eq rfl; Palomar record same fc commit; CI axioms standard + kernel replay; hand proof rederived; wording nits) |
| 2026-12-06 | 840 lower-bound dead end | PR 4609 | heuristic note (unions of Sidon pieces) + ACHIEVEMENTS merge time 7:34 PM ET | PASS (notes; time matches merge 00:34:56Z; heuristics rechecked; nit: cross-family equation) |
| 2026-12-06 | 840 parked + QS-1 note | PR 4610 | papers/erdos840-quasi-sidon/note.md, CRV citation, method floor 1.6315, Gemini triage | PASS (notes; no over-claim; CRV arXiv checked; floor vs Tao 1a page) |
| 2026-12-07 | TH-78 audit | PR 4611 | in-house audit of Xiang's thrackle C78 ≤ 5/4 (census, isolve.py, lratck.c) | PASS (notes+code; isolve.py read, cuts sound; reruns cycle controls + theta:1,2,11 UNSAT; census counts 40/48/126; d=12/14/≥16 charge tables recomputed) |
