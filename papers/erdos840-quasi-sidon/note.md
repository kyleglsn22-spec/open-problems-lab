# Quasi-Sidon sets and the autoconvolution constant

*Christopher Gilson, with Claude (Anthropic). Short note, December 2026. Lean-checked; internal audit only. Outside review is welcome.*

## Summary
A set `A ⊆ {1,…,N}` is *quasi-Sidon* if `|A+A| = (1+o(1))|A|²/2`. Erdős asked how large such a set can be (erdosproblems.com/840).
Write `|A| ~ c√N`. The known range for the best constant was `2/√3 ≤ c ≤ 1.8639`:
- the lower bound is Erdős (1981) and Erdős–Freud (1991);
- the upper bound is Pikhurko (2006);
- a December 2026 Lean development by Sullivan proves `1.857`.

We show:

> **Theorem.** If quasi-Sidon sets of size `~ c√N` exist, then `c² · C_1a ≤ 4`. Here `C_1a` is the autoconvolution
> constant (constant 1a in Tao's table of optimisation constants).

With the Lean-proved bound `C_1a ≥ 1.31` (Akhtyamov, 2026), this gives **`c ≤ 20/√131 ≈ 1.7474`**.

The theorem is proved in Lean 4 against the definitions in Google DeepMind's formal-conjectures repository, `Erdos840.IsQuasiSidonConstant` and `Constant1a.C1a`, which we use unchanged.
- The numerical step uses Akhtyamov's theorem as a stated hypothesis, because it is built on a newer Lean version than ours.
- The proof uses only Lean's three standard axioms.

## The idea
Replace each element `a` of `A` by a box of width `h` starting at `a`, and call the sum of these boxes `g`.
- Each sum `s ∈ A+A` contributes a tent of mass `h²` to `g∗g`.
- A window of length `h` holds at most `h` integers.
- So at every point `g∗g` is at most `2h²`, plus `2h` for each "lost" sum.

Writing `E` for the number of lost sums, `E = C(|A|+1, 2) − |A+A|`, this gives
`(g∗g)(z) ≤ 2h² + 2hE` for every `z`.

Rescale `g` to live on `[−1/4, 1/4]` and apply the definition of `C_1a`. This gives the finite inequality
`C · |A|² ≤ 4(N + h)(1 + E/h)` for every admissible `C`.
A quasi-Sidon set has `E = o(N)`. Taking `h = ⌈εN⌉` and letting `N → ∞`, then `ε → 0`, gives `C c² ≤ 4`.

The full hand proof is in `ledger/erdos-840.md` and the Lean proof is in `Lab/Erdos840/`.

## Credit and what is new
**Prior work.**
- Links between Sidon-type sets and autoconvolution constants are classical. See Cilleruelo, Ruzsa and Vinuesa, "Generalized Sidon sets", Adv. Math. 225 (2010), and Matolcsi–Vinuesa (2010).
- The specific link `c ≲ 2/√C` for quasi-Sidon sets, through a weak-limit argument, is noted without proof in the README of Sullivan's repository (github.com/Sully2490/erdos-840).
- The box-and-window idea goes back to Cloninger–Steinerberger (2017).

**Ours.**
- A finite proof, with no measures or limits of functions, Lean-checked.
- Plugging in the Lean-proved value `C_1a ≥ 1.31`.

## Limits
- **The method has a floor.** It cannot go below `2/√C_1a`, and `C_1a ≤ 1.50267`, so the best it can ever give is about `1.6315`. Beating that needs more than the supremum of `g∗g`, for example the fact that `g∗g` is nearly flat for a quasi-Sidon set.
- **Unverified constants.** An unverified candidate `C_1a ≥ 1.3603` on Tao's table would give `c ≤ 1.7148`. We do not claim it.
- **The lower bound is untouched.** We did not improve `2/√3`. Our notes on why natural constructions fail are in the ledger, under Dead ends.

## Status
- Internal audit: PASS (PRs 4608 and 4609 in this repository).
- Not yet reviewed by an outside expert.
