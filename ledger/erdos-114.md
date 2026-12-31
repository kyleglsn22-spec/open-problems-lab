---
problem: Erdős Problem #114 (Erdős–Herzog–Piranian lemniscate length), $250
source: https://www.erdosproblems.com/114
lean_statement: explorer/erdos114/OurCheck.lean (our statement, closed by Zhang's Lean proof)
status: solved (by others)
---

# Erdős #114: longest polynomial lemniscate

## Statement
For a monic complex polynomial p of degree n, is the length of {z : |p(z)| = 1} largest when p(z) = zⁿ − 1?

## Known results
| Bound or result | Reference | Checked by us? |
| --- | --- | --- |
| n = 2; f(n) ≤ 9.173n | Eremenko–Hayman 1999 | no |
| z^n − 1 is a local maximiser; f(n) ≤ 2n + O(n^{7/8}) | Fryntov–Nazarov 2009 | no |
| true for all large n | Tao, arXiv:2512.12455 (Dec 2025) | no |
| n = 3 | Dahlke, zenodo 10.5281/zenodo.20318611 (May 2026) | no |
| true for every n, with equality cases | Zhang, arXiv:2611.12830 (9 Nov 2026) | yes: his Lean formalization built and checked by us |

## Claims
| ID | Claim | Author (person + AI/model) | Status | Evidence |
| --- | --- | --- | --- | --- |
| EHP-R1 | Independent build and check of Zhang's Lean proof (commit f40d41f): full build, own Mathlib-only statement incl. equality cases, standard axioms only, per-module kernel replay | Kyle + Claude Opus 5.5 | draft | [explorer/erdos114](../explorer/erdos114/README.md) |

## Log
- 2026-11-30: EHP-R1. Built Zhang's `lean/` (4,708 modules) on Linux/4 cores/16 GB; heavy `SepticFineStrips/LargeTop`
  files had to be built one at a time (parallel jobs ran out of memory). Our statement checks; axioms
  propext, Classical.choice, Quot.sound. `leanchecker --fresh EHP.MainTheorem` (replay of all of Mathlib too) did not
  finish in 2 hours single-threaded; we replayed each EHP module separately instead.
- 2026-11-29: scouted; Zhang's proof found, problem dropped as an attack target.

## Dead ends
- Attacking #114 ourselves: solved by Zhang (Nov 2026) before we started.
