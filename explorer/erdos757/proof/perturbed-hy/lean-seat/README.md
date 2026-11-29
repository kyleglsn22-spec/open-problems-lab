# Lean seat: P0 and P1 for the 9001/17000 plan

Scratch work for `../../seat2-perturbed-hy.md` §7, at weight `17000 τ ≤ 4009 n + 3990 m + 983 h`
(strict slack 1021). Nothing here is part of `Lab/`.

Reproduce from the repo root:

```
explorer/erdos757/proof/perturbed-hy/mkcopy.sh 4009 3990 983 1021
python3 explorer/erdos757/proof/perturbed-hy/fixes.py
python3 explorer/erdos757/proof/perturbed-hy/lean-seat/apply_p0p1.py
python3 explorer/erdos757/proof/perturbed-hy/lean-seat/apply_hs.py
python3 explorer/erdos757/proof/perturbed-hy/sorryloop.py Lab.HYd.Theorem6
patch -p1 < explorer/erdos757/proof/perturbed-hy/lean-seat/class-k-hr.patch
```

* **P0, proved** (`Pendant.lean`, `MinCex.no_pendant`, standard axioms only): a minimal
  counterexample has no pendant `H₁₀`/`H₁₀'` (`IsPendant`: a copy attached through one edge `f`,
  no outside edge meets its 7 inner vertices) whose leaf is inner. Reduction: delete the 7 inner
  vertices, add a 3-vertex inner cover of the gadget minus `f` (`pend_cover`, by `decide` for all
  valid `(l, a, b)` in `PendT0..4.lean`); `7·4009 + 6·3990 − 983 = 51020 ≥ 3·17000`.
* **P1, applied** (`apply_p0p1.py`): `HasExc` also counts an inner degree-1 vertex of a pendant
  gadget. `IsClosed.hasExc` and Claim45 are re-proved; claim6 gets a third case, discharged by
  the open stub `MinCex.p2` (this is where P2 goes).
* **Result** (`failures-p0p1-4009-3990.txt`): exactly the 4 baseline `omega` failures remain
  (Claim46:318 Hr, Claim46:465 Hs, Claim11b:109, Claim13:143). P1 breaks nothing else.
* **Claim46:465 Hs, closed** (`apply_hs.py`): the step only needed the paper's count
  `h(Hs) ≤ 2(c − 3)`, which `card_nbr_sdiff_le` already gives; the stated bound is now
  `983 h + 11005 ≤ 3990 c`. Remaining: Claim46:318 Hr, Claim11b:109, Claim13:143, stub `p2`.
* **Class K** (`class-k-hr.patch`, which also carries the Hr closure below): the induction runs over linear, `F₇`-free hypergraphs with no
  nonempty 3-regular sub-hypergraph (`No3Reg`; for real sets it follows from sparsity). `MinCex`
  gets a field `K`, every reduction lemma takes `No3Reg E'`. Subset reductions use
  `No3Reg.mono`; Claim 4.3's `H₂` uses `No3Reg.insert_fresh`; Claim 7.6 uses
  `No3Reg.insert_of_deg` (each vertex of `S₀` has degree 2 after adding it). The final step is
  now three lines: Claim 10 makes a minimal counterexample 3-regular, which `K` forbids, so
  Claims 11–15 (and the gaps Claim11b:109, Claim13:143) are no longer used.
  `Leaf.H3_K` (Claim 4's `H₃` is in `K`) is **proved**: a 3-regular `Q ⊆ H₃` contains `S₀`;
  delete `s ∈ S₀` from `H − {v₁, v₂}`; the two other `Q`-edges at `s` keep their vertices off
  isolated edges, so `h ≤ 2(c − 2)` and the drop is `≥ 35986 ≥ 35021`.
* **Claim 4.6 Hr, closed.** The one failing sub-case (`deg r = 3`, a non-centre line `ln g k`,
  `k = 3, 4`, isolated in `H₃ − r`) splits three ways (`FCfg.hr_fail`): `|S| = 3` with `S₀` on
  that line goes through P0 (`caseb`: the copy is a pendant gadget); `|S| = 3` otherwise
  (`case3`, 10 labels) and `|S| = 4` (`case4`, 11 labels; `z ∉ R` by Claim 4.3) go through the
  local deletion lemma `LocPic.no_local` (`LocalDel.lean`: labelled local picture, outside
  unknown, isolated edges counted with Claim 2). The case tables are exhaustive `decide +kernel`
  enumerations inside Lean (`HrT0..2.lean`, 84 lemmas, one per `(k, l, |S|, A₁)`, each over all
  `A₂` and `pos`; dispatcher `HrDisp.lean`), with witness deletions from `hr-gen/`. Cost: about
  45 min of kernel time and ~11 GB peak per file, so far too heavy for CI as is.
* **Gaps `theorem6K` still depends on** (walking its dependencies): only `MinCex.p2`.
