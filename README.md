# Open Problems Lab

[![Lean checks](https://github.com/kyleglsn22-spec/open-problems-lab/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/kyleglsn22-spec/open-problems-lab/actions/workflows/lean.yml)
[![License: Apache 2.0](https://img.shields.io/badge/license-Apache%202.0-blue.svg)](LICENSE)

Machine-checked proofs, in [Lean 4](https://lean-lang.org) with [mathlib](https://github.com/leanprover-community/mathlib4),
of results on lesser-known open problems in combinatorics and Boolean function analysis.

**[See everything this lab has done on one page: RESULTS.md](RESULTS.md)** (new results, first formal proofs, searches that ruled things out, and ecology, each with its status and proof link).

Every theorem listed below builds in this repository's CI with **no `sorry`**, depends only on
Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`; no `native_decide`),
and is re-checked by the independent kernel checker `leanchecker`. Where a statement exists in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
(pinned in `lakefile.toml`), we prove exactly that statement.

## Results

| Problem | Result | Lean theorem | Origin of the mathematics |
| --- | --- | --- | --- |
| [Erdős #757](https://www.erdosproblems.com/757): the largest c such that every finite (4,5)-set A ⊂ ℝ has a Sidon subset of size ≥ c·\|A\| | c ≤ 5/9 | [`sSup_le_five_ninths`](Lab/Erdos757/FiveNinths.lean) | reader submission 7bkzb8 on erdosproblemaday.com (Oct 2026, not peer reviewed); Lean proof for every size is ours |
| | c ≤ 4/7 | [`sSup_le_four_sevenths`](Lab/Erdos757/FourSevenths.lean) | Ma–Tang, [arXiv:2602.23282](https://arxiv.org/abs/2602.23282) |
| | c < 3/5 (via c ≤ 7/12) | [`erdos_757_upperBound`](Lab/Erdos757/UpperBound.lean) | Gyárfás–Lehel (1995) |
| | c ≥ 9/17, with no assumptions: includes a full Lean proof of the Henning–Yeo (2021) hypergraph transversal bound it relies on (their Theorem 7, via the bound in their Theorem 6) | [`erdos_757_lowerBound`](Lab/Erdos757/Unconditional.lean) | Ma–Tang; Henning–Yeo |
| Davenport constant: van Emde Boas–Kruyswijk conjecture D(C_n^r) = r(n−1)+1 (1969) | false for C_6^15 | [`not_vanEmdeBoasKruyswijk`](Lab/Davenport/VanEmdeBoasKruyswijk.lean) | Gao–Geroldinger–Wang–Zeng, [arXiv:2611.24775](https://arxiv.org/abs/2611.24775) |
| | false for all n ≡ 2 (mod 4), n ≥ 6, r ≥ 5n/2 | [`vEBK_fails`](Lab/Davenport/GeneralFamily.lean) | Gao–Geroldinger–Wang–Zeng |
| | D(C_n^r) ≥ r(n−1)+1+⌊(r−1)/(5k−1)⌋ for n = 2k ≡ 2 (mod 4), n ≥ 6, every r (their Theorem 1.1 in full) | [`ggwz_floor`](Lab/Davenport/FloorTerm.lean) | Gao–Geroldinger–Wang–Zeng |
| List Total Colouring Conjecture: χ''_ℓ(G) = χ''(G) for every (multi)graph (late 1990s) | false: a cubic 20-vertex graph with χ'' = 4 that is not totally 4-choosable | [`not_listTotalColouringConjecture`](Lab/ListTotal/Counterexample.lean) | Noel, [arXiv:2609.38417](https://arxiv.org/abs/2609.38417) |
| Non-abelian Gyarmati–Matolcsi–Ruzsa inequality (2010, Problem 1.3) | false for four sets in a class-two group of order 2^17 = 131,072 (**new**: smallest published four-set example had order 518,400) | [`not_nonAbelianGMR`](Lab/GMR/Counterexample.lean) | Ours, building on Elsholtz's template ([arXiv:2611.12776](https://arxiv.org/abs/2611.12776)); disproof by Nair–Namayandeh–Zhu ([arXiv:2611.00156](https://arxiv.org/abs/2611.00156)) |
| Claw-free Schur-positivity conjecture (Stanley 1998, credited to Gasharov): X_G is Schur-positive for every claw-free graph | false: the 12-vertex line graph G = L(H), with [s_(3,3,3,3)] X_G = −64 | [`not_clawFreeSchurPositivity`](Lab/ClawFree/Counterexample.lean) | Prajapati, [arXiv:2607.26364](https://arxiv.org/abs/2607.26364); independently Matherne–Morales, [arXiv:2607.21508](https://arxiv.org/abs/2607.21508) |
| | also false for the other minimal counterexample (12 vertices, 21 edges, graph6 ``K?`CR@`bAbRB``), with [s_(3,3,3,3)] X_G = −40 | [`ClawFree.Second.not_clawFreeSchurPositivity`](Lab/ClawFree2/Counterexample.lean) | Prajapati, [arXiv:2607.26364](https://arxiv.org/abs/2607.26364) (Prop. 4); Wang–Zhang–Zhao, [arXiv:2607.27166](https://arxiv.org/abs/2607.27166) |
| Partial List Colouring Conjecture (Albertson–Grossman–Haas 2000): from any ℓ-lists, at least nℓ/χ_ℓ(G) vertices can be properly coloured | false: a 14-vertex graph with χ_ℓ = 3 and 2-lists from which at most 9 < 28/3 vertices can be coloured | [`not_partialListColouringConjecture`](Lab/PartialList/Counterexample.lean) | Noel, [arXiv:2609.23291](https://arxiv.org/abs/2609.23291) |
| Gap-one conjecture for equitable colouring of block graphs (Dybizbański–Furmańczyk–Mkrtchyan 2024): χ_=(G) ≤ L(G)+1 | false: a connected 32-vertex block graph with L = 7 and equitable chromatic number 9 | [`not_gapOneConjecture`](Lab/BlockEquitable/Counterexample.lean) | Lauri, [arXiv:2608.14517](https://arxiv.org/abs/2608.14517) |
| | the gap is unbounded: for all d ≥ 2, k ≥ 4d−1, a connected block graph with L = k and χ_= = k + d (Lauri's Theorem 2 in full) | [`lauri_family`, `gap_unbounded`](Lab/BlockEquitable/Family.lean) | Lauri, [arXiv:2608.14517](https://arxiv.org/abs/2608.14517) |
| Leaf conjecture for local antimagic colouring (Bača et al. 2022): χ_la(T) ≤ ℓ(T)+2 for every tree | false, and no constant works: for every r ≥ 2 a caterpillar with r internal vertices and χ_la = ℓ + r (every labelling antimagic) | [`not_leafConjecture`, `no_constant`](Lab/LocalAntimagic/Family.lean) | Brondani–França, [arXiv:2610.22783](https://arxiv.org/abs/2610.22783) |
| Chung–Graham–Spiro gap-set conjecture for slow Fibonacci walks: D_ℓ = U_ℓ for all ℓ | false: 9 ∈ U_4 but 9 ∉ D_4 (self-contained proof, no CGS results assumed) | [`nine_mem_up_not_down`, `not_gapSet_conjecture`](Lab/FibWalk/Main.lean) | Aliabadi, [arXiv:2609.04473](https://arxiv.org/abs/2609.04473) |
| Bipanchromatic conjecture (Lalou et al. 2026): χ_B = χ_P − ⌈α/2⌉ for every hypergraph | false: sunflowers S_n have χ_P = n+1, α = n, χ_B = n, so the gap is unbounded (S_3 has 6 vertices) | [`not_conjecture`, `excess_unbounded`](Lab/Bipanchromatic/Sunflower.lean) | Novaković–Jojić, [arXiv:2610.27133](https://arxiv.org/abs/2610.27133) |
| Bencs–Csikvári conjecture (2023): every graph with minimum degree ≥ 3 has at most ∏ deg(v) spanning forests | false: `K_{a,b}` has at least (a+1)^b spanning forests but ∏ deg = b^a·a^b; `K_{3,38}` works, and every a ≥ 3 gives one | [`not_conjecture`, `counterexample_for_every_a`](Lab/SpanningForests/Counterexample.lean) | Wu–Lu–Dong, [arXiv:2611.18076](https://arxiv.org/abs/2611.18076) |
| Chen–van der Holst–Luo–Ma conjecture (2026): every loopless multigraph has a cyclic odd-fold cover with chromatic index exactly L_ℓ(G) | false: Wang's Petersen-based 9-regular multigraph F_3 has L_3 = 9, but no cyclic 3-fold cover is 9-edge-colourable | [`not_conjecture`, `no_nine_colouring`](Lab/OddFoldCovers/Petersen.lean) | Wang, [arXiv:2611.13394](https://arxiv.org/abs/2611.13394) |
| [Degree vs sensitivity](https://teorth.github.io/optimizationproblems/constants/37a.html) (Tao's constant C37) | no Boolean function of degree ≤ 4 has sensitivity 10 | [`no_degree4_sensitivity10`](Lab/C37/Degree4.lean) | Koshta (2026) result; our shorter two-block proof |
| [Relevant variables](https://teorth.github.io/optimizationproblems/constants/44a.html) (Tao's constant C44) | C44 ≥ 3/2 | [`three_halves_le`](Lab/C44/LowerBound.lean) | Chiarelli–Hatami–Saks, [arXiv:1801.08564](https://arxiv.org/abs/1801.08564) |
| [Box-free cubes](https://arxiv.org/abs/2611.19635) (Alm–Miller): the largest n such that [n]³ can be 2-coloured with no monochromatic 2×2×2 box (known: 10 ≤ n ≤ 20; 11 by Jac0xb) | a box-free 16-cube exists, so 16 ≤ n ≤ 20 (in their notation m(n) = 0 for n ≤ 16) | [`exists_boxFree_16`](Lab/BoxFree/Cube16.lean) | **Ours** (doubling construction); problem and upper bound 20 by Alm–Miller, [arXiv:2611.19635](https://arxiv.org/abs/2611.19635) |
| | box-free 14-cube | [`exists_boxFree_14`](Lab/BoxFree/Cube14.lean) | **Ours** (helper SAT search) |
| | box-free 12-cube | [`exists_boxFree_12`](Lab/BoxFree/Cube12.lean) | **Ours**; the first box-free 11-cube is Jac0xb's (Nov 2026) |

Where the mathematics is someone else's, our contribution is the formal verification; as far as
we could find, these are the first machine-checked proofs of these results (we may have missed
something, and corrections are welcome). Box-free cube results that are not Lean theorems (doubling cannot go past 16, no doubled 16-cube can grow, a non-doubled 16-cube, the 3×8 and 4×8 bricks at 84) are in [RESULTS.md](RESULTS.md) with their status. A dated plain-language log is in
[ACHIEVEMENTS.md](ACHIEVEMENTS.md), and each problem's full notes, sources, computations and dead
ends are in [`ledger/`](ledger/).

## Verify it yourself

You need [elan](https://github.com/leanprover/elan) (the Lean version manager); everything else is
pinned (`lean-toolchain`, `lake-manifest.json`).

```sh
git clone https://github.com/kyleglsn22-spec/open-problems-lab && cd open-problems-lab
lake exe cache get          # download prebuilt mathlib
lake build                  # compile every proof
bash scripts/check_no_sorry.sh
lake env lean scripts/Axioms.lean   # prints the axioms each main theorem uses
bash scripts/check_kernel.sh        # independent kernel re-check (needs ~8 GB RAM)
```

The same steps run on every pull request and push; see the [Actions tab](https://github.com/kyleglsn22-spec/open-problems-lab/actions).

## Repository layout

| Path | Contents |
| --- | --- |
| [`Lab/`](Lab/) | Lean proofs, one folder per problem |
| [`WORKFLOW.md`](WORKFLOW.md), [`QUEUE.md`](QUEUE.md) | How to help with a team search, and the ordered list of tasks |
| [`ledger/`](ledger/) | One file per problem: statement, known results, our claims, attempts and dead ends |
| [`explorer/`](explorer/) | Computer searches, certificates and their exact checkers (Python/C) |
| [`audit/`](audit/) | Independent re-implementations used to cross-check computations |
| [`scripts/`](scripts/) | CI checks: no `sorry`, axiom audit, kernel replay |
| [`RESULTS.md`](RESULTS.md) | One-page summary of all results, generated from [`results/results.toml`](results/results.toml) by `scripts/make_results.py` |
| [`ACHIEVEMENTS.md`](ACHIEVEMENTS.md) | Dated log of results |

## How this was made

This is a small project run with AI assistance: Claude (Anthropic) wrote the Lean proofs and
search code, and a separate AI session reviewed each claim, checking that every Lean statement
matches the problem as published and re-running computations with independently written code.
The Lean kernel, not any AI or person, is the judge of correctness; the remaining human-trust
points are the *statements* (please check them).
Since 2026-11-27 all work happens here in the open; see [WORKFLOW.md](WORKFLOW.md) for how. Notes
dated before then that say "PR #n" refer to the earlier private working repository, not to this
repository's pull requests.

## Contributors

- **Christopher Gilson**: lead.
- **Ben Bailey (RocketSloth)** ([GitHub](https://github.com/RocketSloth)): helper searches.

Results that the helper searches took part in credit both.

## Citing

See [CITATION.cff](CITATION.cff) (GitHub's "Cite this repository" button). Please also cite the
original authors of each result listed above.

## Contact

Found a mistake, or a prior formalization we missed? Please [open an issue](https://github.com/kyleglsn22-spec/open-problems-lab/issues).
See [CONTRIBUTING.md](CONTRIBUTING.md).
