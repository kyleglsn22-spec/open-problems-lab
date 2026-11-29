# Alon's coupon-collector conjecture, d = 2: which union of cycles is slowest?

Follow-up to ALON-1 (`Lab/AlonCoupon/`, `ledger/alon-coupon-collector.md`). Deng–Wang (arXiv:2611.11345) show
Alon's conjecture fails for every `d ≥ 2`, and that for `d = 2` every extremal graph (largest expected coverage time
`cc`) has all but at most six vertices in `C₄` components. **Which** graph is extremal for each `n` is left open.

A 2-regular graph is a disjoint union of cycles, i.e. a partition of `n` into parts `≥ 3`, so for each `n` the
question is a finite computation. `search.py` computes `cc` for every such graph (exact dynamic programme over the
`2ⁿ` covered sets, same recursion as the Lean proof) and ranks them.

Self-test: `python3 search.py --selftest` must print `SELFTEST PASS alon-d2-search 1.0`. It reproduces the Lean
values for `3K₃` and `C₄ ⊔ C₅` and the paper's eqs. (24) `cc(3C₄)` and (25) `cc(4K₃)` exactly.

## Results so far
| n | Slowest | Next | Log |
| --- | --- | --- | --- |
| 9 | C4+C5 (16.1205) | C3+C6 = 3C3 (15.8263) | `logs/n09-13.json` |
| 10 | C4+C6 = C3+C3+C4 (18.5216) | C3+C7 | `logs/n09-13.json` |
| 11 | C3+C4+C4 (21.2935) | C4+C7 | `logs/n09-13.json` |
| 12 | 3C4 (24.1339) | C3+C4+C5 | `logs/n09-13.json` |
| 13 | C4+C4+C5 (26.2239) | C3+C4+C6 = 3C3+C4 | `logs/n09-13.json` |

Ties such as `C4+C6 = C3+C3+C4` are exact (the log has the fractions for n ≤ 14). For n ≥ 15 the script
uses floats only, so report a tie there as "equal to float precision".

## Cost
Pure Python, one core: n = 16 takes about 5 s; each step up in `n` costs roughly 2.7–3 times more. n = 20 is about
6 minutes, n = 22 about 45–60 minutes; n ≥ 23 needs a faster implementation (C, or using the symmetry of each cycle).
Memory is one float per covered set (n = 22: about 4 million entries, well under 1 GB).
