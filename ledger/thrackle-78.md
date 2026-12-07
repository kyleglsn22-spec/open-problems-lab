---
problem: Conway's thrackle constant (Tao's optimisation-constants table, row 78a)
source: https://teorth.github.io/optimizationproblems/constants/78a.html
lean_statement: none yet
status: audited (Xiang's 5/4 bound: internal audit PASS)
---

# Conway thrackle constant C78: independent audit of the claimed 5/4 bound

## Statement
A *thrackle* is a drawing of a graph in the plane in which every two edges meet exactly once: either at a shared
endpoint, or at one proper crossing. Let `t(n)` be the largest number of edges in a thrackle with `n` vertices, and let
`C78 = sup t(n)/n`. Conway's thrackle conjecture says `t(n) ≤ n`, which is the same as `C78 = 1`.

## Known results
| Bound or result | Reference | Checked by us? |
| --- | --- | --- |
| `C78 ≥ 1` (cycles of length ≥ 5 are thrackles) | Woodall 1971 | standard |
| `C78 ≤ 4/3` | Simon, arXiv:2610.31589 (Oct 2026); Tomar (Nov 2026, Lean) | no |
| `C78 ≤ 5/4`, unrefereed, listed with an asterisk | C. Xiang, doi:10.5281/zenodo.24792751 (1 Dec 2026), code github.com/xccElephant/conway-thrackle-5-4 | **this audit** |

## What Xiang's proof needs
1. **Theorem 1.1 (computer).** No thrackle on `n ≤ 14` vertices has more edges than vertices. For `n ≤ 12` this is Pammer (2014) and Simon (2026). For `n = 13, 14` it rests on 88 SAT refutations, one per "minimal bicycle" (40 for `n = 13`, 48 for `n = 14`).
2. **Theorem 1.2 (computer).** Five 15- and 16-vertex graphs are not thrackleable: DB(6,12,−2) = Θ(2,4,10), DB(8,8,0), DB(8,10,−2) = Θ(2,6,8), DB(8,8,1), and DB(8,10,−1) = Θ(1,7,9).
3. **Theorem 1.3 (hand proof).** A discharging argument on the sphere or the projective plane (target charge 10, with a cycle-mean bound for faces of degree ≥ 16), plus a block-cut reduction after Conway's triangle doubling. This gives `m ≤ ⌊5(n−1)/4⌋` for `n ≥ 5`, so `C78 ≤ 5/4`.

## Audit findings (in-house, 2026-12-06)
| ID | Check | Result |
| --- | --- | --- |
| TH-A1 | Hand proof, Sections 2 and 4–5 (Lemmas 2.1, 2.2, 4.1–4.4, Prop. 5.1, Cases 1–3 of Thm 1.3), read twice line by line | No error found. Every bicyclic subgraph used has at most 14 vertices or is one of the five graphs of Theorem 1.2. The charge tables for faces of degree 12 and 14 and the cycle-mean bound (10/27) for degree ≥ 16 recomputed by hand. |
| TH-A2 | Cited inputs | Lovász–Pach–Szegedy (bipartite thrackles are planar) and Cairns–Nikolayevsky 2009 (a non-bipartite generalized thrackle on the sphere gives a parity embedding in a non-orientable surface of Euler characteristic 1, the projective plane) are used as stated. Conway doubling (Fulek–Pach, Lemma 5). Accepted, not re-proved. |
| TH-A3 | Counts of minimal bicycles | Recomputed: 126 (n ≤ 12), 40 (n = 13), 48 (n = 14). Match. |
| TH-A4 | Xiang's own certificates, spot replay | Both 15-vertex units in `proofs_v2_15v_2.tar.xz` (DB(8,8,0), DB(8,10,−2); archive SHA-256 matches the manifest) pass **our own** strict-RUP LRAT checker, written for this audit (`explorer/thrackle-78/lratck.c`): empty clause derived, no RAT steps. Building upstream lrat-check/cake_lpr was not possible here. |
| TH-A5 | **Independent re-solve.** A SAT/CEGAR solver written from scratch (`explorer/thrackle-78/isolve.py`): our own planarisation genus code, own cut generation, own exact path templates; shares no code with Xiang's repository. | See below. |

**TH-A5 details.**
- **Positive controls.**
  - Cycles C5–C9, two trees and pendant graphs come out thrackleable, as they should.
  - C4, C4 with a pendant edge, and 11 small minimal bicycles come out non-thrackleable.
  - The final CNFs of the small cases were re-solved with Glucose and MiniSat: all UNSAT.
- **Local catalogue cross-check.** Our own count of genus-0 local configurations on a labelled 4-edge path is 6, and on a 5-edge path is 40. These match Xiang's catalogue (6 and 40).
- **The five graphs of Theorem 1.2.** All are non-thrackleable by our solver.
  - DB(8,8,0) and DB(8,10,−2) were solved in one piece (41 and 52 minutes).
  - DB(6,12,−2), DB(8,8,1) and DB(8,10,−1) were split into the 4 combinations of rotations at the two degree-3 vertices (an exhaustive split), and every part is UNSAT.
- **The 88 graphs of Theorem 1.1 (n = 13, 14).** All 88 are non-thrackleable by our solver (one run each, 13–779 s, about 7.9 CPU-hours in total). The 5 key graphs took about 7.3 CPU-hours. Results: `explorer/thrackle-78/census_results.jsonl` and `key_graphs.jsonl`.
- **Scope of the evidence.** Our UNSAT answers come from CaDiCaL 1.9.5 via PySAT. For our runs we did not produce or check proof certificates. The evidence is agreement between two independent encodings, not a formal certificate.

**Verdict: PASS (internal audit; outside review welcome).** We found no error in the hand proof. Every computer fact it uses, the 88 graphs with 13–14 vertices and the 5 graphs with 15–16 vertices, was re-derived by an independent encoding and solver, and two of Xiang's own certificates were replayed with an independent checker. What is still taken on trust: the cited theorems in TH-A2, Pammer/Simon for `n ≤ 12`, and the correctness of CaDiCaL on our runs (no certificates were produced). Nothing here is Lean-checked. We believe `C78 ≤ 5/4` is correct.

## Log
- 2026-12-07: all 88 graphs with 13–14 vertices and all 5 key graphs re-solved independently: UNSAT throughout. Verdict PASS (internal).
- 2026-12-06: audit started after the project lead picked it (shortlist round C). Paper, code and the 15-vertex archive downloaded and checked against the Zenodo/GitHub manifests.

## Dead ends
- Building upstream `lrat-check` / `cake_lpr` from source in our cloud session was refused by the sandbox, so we wrote our own LRAT checker instead.
