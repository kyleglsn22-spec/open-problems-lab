# Erdős #114: independent re-check of Zhang's Lean proof

Erdős Problem [#114](https://www.erdosproblems.com/114) ($250, Erdős–Herzog–Piranian 1958) asks whether, among monic
complex polynomials of degree n, the curve {z : |p(z)| = 1} is longest for p(z) = zⁿ − 1.

Teng Zhang (arXiv:2611.12830, 9 Nov 2026) proved it for every n. On 24 Nov 2026 he published a full Lean 4
formalization (repository `zhangteng2000/ehp-lemniscate-verification-20261108`, commit `f40d41f`, folder `lean/`,
about 4,700 files and 834,000 lines; Lean 4.35.0, mathlib `56a0058`).

**This folder is not our proof.** It records an independent build and check of Zhang's formalization by this lab.

## What we checked

1. **Source scan.** No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`,
   custom `macro`/`syntax`/`elab`, `#eval` or notation overrides in `lean/EHP`. The only new instances are
   `Decidable` instances for certificate predicates and one `IsProbabilityMeasure` instance.
2. **Full build** on our own machine (Linux, 4 cores, 16 GB): `lake build EHP` completed (8,615 jobs, 0 errors).
3. **Our own statement.** [OurCheck.lean](OurCheck.lean) states the conjecture ourselves, using only Mathlib's
   1-dimensional Hausdorff measure `μH[1]`, `Polynomial.Monic` and `natDegree`, and closes it with Zhang's
   `EHP.erdos_herzog_piranian`. Output: [logs/our_statement_check.txt](logs/our_statement_check.txt).
   Both theorems use only `propext`, `Classical.choice`, `Quot.sound`.
4. **Kernel replay.** `leanchecker` re-checks every declaration of every `EHP` module in Lean's kernel:
   [logs/kernel_replay.txt](logs/kernel_replay.txt).

Step 3 also restates the equality cases (equality exactly for p = (z − z₀)ⁿ − e^{iθ}).

## Reproduce

[reproduce.sh](reproduce.sh). The heavy certificate files need to be built one at a time on a 16 GB machine.
