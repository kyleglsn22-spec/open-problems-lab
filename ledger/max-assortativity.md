---
problem: Maximum assortativity of a fixed degree sequence (how does it depend on the degree distribution?)
source: Question posed to the lab by Jeremy F. Alm (2026), arising from Alm and Mack, arXiv:1606.08768
lean_statement: none yet
status: active
---

# Maximum assortativity for a fixed degree sequence

## Statement
Fix a degree sequence d. Over all simple graphs with exactly these degrees, what is the largest possible
assortativity r (Newman's degree correlation coefficient)? How does this maximum depend on the degree
distribution, especially for power-law (scale-free) sequences?

Background: Alm and Mack generated `barabasi_albert_graph(1000, 3)` networks and rewired copies (with the
Xulvi-Brunet–Sokolov greedy swap) towards r = -0.3, ..., 0.3. Sometimes the run "got stuck" below 0.3. Alm later
found, by extensive search, that for some sequences the global maximum itself seems to be small: the obstruction is
not the search algorithm. He asked for a mathematically useful description of how the maximum depends on the
degree distribution.

## Known results
| Bound or result | Reference | Checked by us? |
| --- | --- | --- |
| With d fixed, r is an increasing affine function of S = sum over edges of d_u d_v, so max r is a maximum-weight b-matching on the complete graph (polynomial time); greedy rewiring is close on ER/BA/real networks | Winterbach, de Ridder, Wang, Reinders, Van Mieghem, Eur. Phys. J. B 85 (2012) 151 | method reproduced via degree classes (MA-1) |
| Natural greedy rewiring and wiring heuristics can fail to reach the maximum | Stokes and Weber, arXiv:1705.00382 | not needed |
| Joint degree matrix realisable by a simple graph iff e_kl <= n_k n_l, e_kk <= C(n_k,2), row sums k n_k | Stanton and Pinar, ACM JEA 17 (2012); Amanatidis, Green, Mihail (2008) | used, and every optimum is rebuilt as an explicit graph and rechecked |
| Maximally assortative scale-free configurations (built by XBS rewiring, assumed extremal); continuum estimates of r_max that vanish as N grows; r < 0 always for exponent below about 2.5 | Menche, Valleriani, Lipowsky, Phys. Rev. E 81 (2010) 046103 | consistent; their r_max is an estimate from a construction, not a proved bound. Our rank bound is a rigorous finite-n upper bound |
| Lower bound of r in scale-free networks depends on the exponent | Yang, Pan, Zhou, Chaos 27 (2017) 033113 | not checked |
| Any limit point of r is non-negative when degrees have infinite third moment (about the negative side) | Litvak and van der Hofstad, Phys. Rev. E 87 (2013) 022801 | not checked |
| Every graph whose degrees follow a power law with exponent below 7/3 has negative r, whatever the wiring | Kaufmann, Schaller, Bläsius, Lengler, PLOS Complex Systems (2026) | consistent with MA-3 |
| Greedy constructions of extremal SF networks, order-of-magnitude r bounds | Shergin, Chala, Udovenko (IEEE PIC S&T 2019) | not checked |

## Claims
| ID | Claim | Author (person + AI/model) | Status | Evidence |
| --- | --- | --- | --- | --- |
| MA-1 | Exact maximum r for any degree sequence via a degree-class integer program (joint degree matrix), with an explicit simple graph rebuilt from the optimum and rechecked; matches brute force on 41 small sequences | Kyle + Claude Opus 5.5 | audited (PR 1362, ledger/audits.md) | `explorer/max-assortativity/maxr.py` (selftest) |
| MA-2 | Alm–Mack setup, `barabasi_albert_graph(1000, 3, seed=s)`, s = 0..199: exact r_max ranges 0.163 to 0.663; 40 of 200 sequences cannot reach r = 0.3 by any wiring. On seeds 0..9 the XBS greedy rewiring ends within 0.003 to 0.008 of the exact maximum | Kyle + Claude Opus 5.5 | audited (PR 1362, ledger/audits.md) | `logs/ba1000-m3-seeds0-199-exact.jsonl`, `logs/ba1000-m3-seeds0-9-greedy-vs-exact.jsonl` |
| MA-3 | Rank ("too few peers") bound: 1 - r >= D_top / V for every graph with the given degrees (proof in the explorer README). Numerically within 3.1e-4 of the exact max on all 200 BA(1000,3) sequences and within 5.4e-4 on 32 power-law samples (exponent 2.2 to 3.5, n up to 10^4); loose (up to 0.19) on dense Erdős–Rényi sequences | Kyle + Claude Opus 5.5 | audited (PR 1362, ledger/audits.md) | `explorer/max-assortativity/README.md`, `logs/ba1000-m3-seeds0-199-rank-bound.jsonl`, `logs/plaw-pilot-rank-bound-gap.txt`, `logs/gaptest-seed2-150.txt` |
| MA-4 | Size dependence for BA(n, 3) (rank bound, an upper limit; compared with the exact maximum only up to n = 3·10^4), 20 seeds: median ceiling 0.37 (n = 10^3), 0.33 (10^4), 0.27 (10^5); share of sequences unable to reach 0.3 grows from 30% to 70% | Kyle + Claude Opus 5.5 | audited (PR 1362, ledger/audits.md) | `logs/ba-scaling-n1e3-1e5.jsonl` |
| MA-C1 | Conjecture: for power-law sequences the rank bound is asymptotically tight, (bound - r_max) / (1 - r_max) -> 0 | Kyle + Claude Opus 5.5 | conjecture | helper chunks (`run_chunk.py plaw`) |

Status is one of: conjecture, draft, Lean-checked, audited, refuted.

## Log
Newest first.

- 2026-11-30: problem opened at J. F. Alm's suggestion; literature check above; exact solver (MA-1), Alm setup (MA-2), rank bound (MA-3), BA scaling (MA-4). Helper chunks: `plaw` exponent grid and `allseq` all sequences with n = 13 to 15.

## Dead ends
- Nearest-degree bound (each vertex picks its d nearest-degree vertices, each edge counted from both ends): valid but loose, about 0.3 above the exact max on BA(1000,3), because it double-counts. Replaced by the rank bound.
- Neighbour-capacity bound (neighbour degree sum <= sum of the d largest degrees): valid but useless for BA (often above 1).
