---
problem: Limit cycles in 3-species Lotka–Volterra communities (a Hilbert 16th-type question)
source: Zeeman (1993); Hofbauer–So (1994); Gyllenberg–Yan (2009); Yu–Han–Xiao (2016); arXiv:2603.24612; arXiv:2611.29524
lean_statement: none yet
status: active
---

# Limit cycles in 3-species Lotka–Volterra communities

## Statement
Three species with Lotka–Volterra dynamics `x_i' = x_i (r_i − Σ_j a_ij x_j)`. How many isolated periodic orbits (limit
cycles, i.e. self-sustained boom-bust oscillations) can such a community have? Is the number bounded? Two species never
have limit cycles. For three competitors Zeeman's classification has 33 classes, and only classes 26–31 can cycle.

We ask the question separately for each **ecological interaction pattern** (who eats whom, who competes, who helps
whom), because the signs of `a_ij` are fixed by the ecology.

## Known results
| Result | Reference | Checked by us? |
| --- | --- | --- |
| 2D Lotka–Volterra: no limit cycles | classical | – |
| Food chains (no loop in the interaction graph, predation only) are globally stable, so no cycles | Volterra's Lyapunov function | – |
| 3 competitors: 2 limit cycles (class 27) | Hofbauer–So 1994 | no |
| 3 competitors: 4 limit cycles in each of classes 26–31 | Gyllenberg–Yan 2009; Wang–Huang–Wu 2011; Yu–Han–Xiao 2016; Hu–Lu–Luo 2023 and arXiv:2603.24612 | no |
| 3 competitors: **8** limit cycles (weak foci of order 5–8, ball-arithmetic proofs) | Wang–Shao–Dai, arXiv:2611.29524 (22 Nov 2026, preprint) | **focus part yes** (LV3-1) |
| Balanced webs (`tri01`, `tri09`), self-limited: no periodic orbits at all, any growth rates | LV3-B1, proved in-house ([note](lv3-balanced-no-cycles.md)); method of Busenberg–van den Driessche 1993; may be folklore (Liang–Jiang 2002 not read) | internal audit passed |
| Which of the 30 self-limited 3-species patterns can cycle at all: 12 never (balanced or predation forest), 18 can (certified) | LV3-B2, in-house ([note](lv3-which-webs-cycle.md)) | internal audit passed |
| Omnivory (intraguild predation): 2 small limit cycles | Qual. Theory Dyn. Syst. 2019, "Hopf bifurcations in a predator–prey model with an omnivore" | not read (paywalled) |

## Module map (best certified count per interaction pattern)
These are the most small limit cycles certified around one coexistence point for each of the 16 triangle patterns (taken up to relabelling). Every number is a **lower bound** on that pattern's maximum. A single weak focus can give at most 8, since 7 free parameters remain on the Hopf surface. Exceeding 8 would need a different mechanism. Search status lives in parent issue #336.

| Pattern | Ecology | Best count | Source | Search status |
| --- | --- | --- | --- | --- |
| `tri00` | three competitors | 8 | arXiv:2611.29524 (re-certified, LV3-1) | control (#350) |
| `tri10` | 1 mutualist of 2 and 3; 2 eats 3 | **8** | LV3-6 | #339, #362 |
| `tri02` | 1 eats 2; 1 and 3 compete; 2 and 3 compete | **8** | LV3-23 | #342, #394, PR 539 |
| `tri03` | 1 mutualist of 2 and 3; 2 and 3 compete | **7** | LV3-5 | #337, #359 |
| `tri05` | 1 and 2 mutualists; 1 eats 3; 2 and 3 compete | **6** | LV3-8 | #340, #390 |
| `tri06` | two predators (1, 3) share prey 2 and compete | **5** | LV3-15 | #348, #391 |
| `tri14` | omnivory: 1 eats 2 and 3; 2 eats 3 | **5** (our earlier conjecture of 3 was wrong) | LV3-16 | #346, #392 |
| `tri15` | predation loop: 1 eats 2, 2 eats 3, 3 eats 1 | **3** | LV3-11 | #347, #393 |
| `tri04` | 1 and 2 mutualists; 3 eats 1; 2 and 3 compete | **7** | LV3-19 | #344, #395 |
| `tri07` | 1 eats 2; 1 and 3 compete; 2 eats 3 | **6** | LV3-22 | #345, #396, #407 |
| `tri08` | one predator (1), two competing prey | **5** | LV3-21 | #388, #389, PR 419 |
| `tri11` | 1 and 2 mutualists; both eat 3 | **7** | LV3-20 | #343, #397 |
| `tri12` | 1 and 2 mutualists; 1 eats 3; 3 eats 2 | **6** | LV3-14 | #349, #398 |
| `tri13` | 1 eats 2 and 3; 2 and 3 mutualists | **7** | LV3-17 | #341, #399 |
| `tri01`, `tri09` | balanced (all mutualist, or equivalent after sign flips) | **0, exact (no periodic orbit of any size, any growth rates)** | LV3-B1 ([proof](lv3-balanced-no-cycles.md)), internal audit passed; first proved upper bound | done |

## Claims
| ID | Claim | Author (person + AI/model) | Status | Evidence |
| --- | --- | --- | --- | --- |
| LV3-23 | Pattern `tri02` (1 eats 2; 1 and 3 compete; 2 and 3 compete; all self-limited): a weak focus of **order 8**, so **8 small limit cycles**, superseding LV3-9's 6. The mildest 8 we have: every entry between 0.31 and 4.0, all growth rates positive (+2.42, +5.00, +4.51). The first 8 in a web that mixes predation with competition (no mutualism). Found by a helper search (#394; seed 6 start 16 and seed 7 start 41 both reach order 8; PR 539) | Kyle + Claude (helper seat, Sonnet 5.5; maintainer Opus 5.5) | audited (internal Auditor PASS at 6e4a24b; drift exponent 17, positive) | `certs/tri02_order8.json` (`cert.py --rad 50 --prec 1100`, L8 = 0.39177, T = 3.7139) |
| LV3-22 | Pattern `tri07` (1 eats 2, 2 eats 3, and 1 and 3 compete; all self-limited): a weak focus of **order 6**, so **6 small limit cycles**. This was the last of the 16 triangle patterns without a certified count, so every pattern now has one. Moderate entries (1 to 22); all three growth rates positive (+8.84, +19.19, +17.24). L6 is small (3.21e−5) but certified nonzero. Found by a helper search (#407, seed 11 start 40, PR 419); all 8 order-6 records from that chunk certify at rad 25 (helper run) | Kyle + Claude (helper seat, Sonnet 5.5; maintainer Opus 5.5) | audited (internal Auditor PASS at 67393a4; drift exponent 13, positive) | `certs/tri07_order6.json` (`cert.py --rad 35 --prec 700`, L6 = 3.2089e−5, T = 16.081). Milder showcase point: `certs/tri07_order6_mild.json` (seed 12 start 94, flagged by the second Auditor; all entries at most 5.2, growth rates +4.33, +2.73, +12.89; `cert.py --rad 35 --prec 700`, L6 = 0.28837, T = 6.4207) |
| LV3-21 | Pattern `tri08` (one predator, 1, eats two competing prey, 2 and 3; all self-limited): a weak focus of **order 5**, so **5 small limit cycles**, superseding LV3-12's 4. A milder point than LV3-12: largest entry about 118, growth rates −121.9 (obligate predator), +39.2, +23.0 (both prey grow on their own). Found in a helper log (PR 419, seed 10 start 94) by the second Auditor, who certified it and two other order-5 points (seed 9 start 93, L5 = −1.034; seed 10 start 6, L5 = −0.2394) | Kyle + Claude (helper seat, Sonnet 5.5; second Auditor; maintainer Opus 5.5) | audited (internal Auditor PASS at 59dddeb; drift exponent 11, negative) | `certs/tri08_order5.json` (`cert.py --rad 30 --prec 600`, L5 = −0.22468, T = 13.867) |
| LV3-20 | Pattern `tri11` (1 and 2 are mutualists and both eat 3; all self-limited): a weak focus of **order 7**, so **7 small limit cycles**, superseding LV3-18's 6. Reached by the maintainer by continuing from the LV3-18 point. L7 is tiny (−7.87e−10) but certified nonzero. Growth rates −2.56, −12.4, +12.5 (entries 0.03 to 11.8) | Kyle + Claude Opus 5.5 | audited (internal Auditor PASS at 23d1828) | `certs/tri11_order7.json` (`cert.py --rad 40 --prec 900`, also rad 60 / prec 1400; L7 = −7.874971e−10, T = 1.1964) |
| LV3-19 | Pattern `tri04` (1 and 2 mutualists; 3 eats 1; 2 and 3 compete): a weak focus of **order 7**, so **7 small limit cycles**, superseding LV3-13's 6. Moderate entries (0.018 to 5.7); growth rates −4.44, +4.53, −2.38. Found by a helper search (#395, seed 6 start 0, PR 424). Note: `certs/tri04_order7_s6_0_cert_output.json` from PR 424 is a failed run at rad 25; use the command here | Kyle + Claude (helper seat, Sonnet 5.5) + Claude Opus 5.5 | audited (internal Auditor PASS at 23d1828) | `certs/tri04_order7.json` (`cert.py --rad 45 --prec 900`, L7 = −29.3506, T = 8.5105) |
| LV3-18 | Pattern `tri11` (1 and 2 are mutualists and both eat 3; all self-limited): a weak focus of **order 6**, so **6 small limit cycles**. L6 is tiny (−9.86e−9) but certified nonzero. Growth rates −3.04, −16.4, +16.9 (entries 0.045 to 14.5). Found by a helper search (#397, seed 5 start 3, PR 422) | Kyle + Claude (helper seat, Sonnet 5.5) + Claude Opus 5.5 | audited (internal Auditor PASS at f524b71) | `certs/tri11_order6.json` (`cert.py --rad 40 --prec 900`, L6 = −9.8647e−9, T = 1.5743) |
| LV3-17 | Pattern `tri13` (1 eats 2 and 3; 2 and 3 are mutualists; all self-limited): a weak focus of **order 7**, so **7 small limit cycles**, superseding LV3-10's 5. Moderate entries (0.021 to 6.9); growth rates −4.14 (obligate predator), −5.60 (prey that needs its mutualist partner), +4.40. Found by a helper search (#399, seed 8 start 2, PR 422) | Kyle + Claude (helper seat, Sonnet 5.5) + Claude Opus 5.5 | audited (internal Auditor PASS at f524b71) | `certs/tri13_order7.json` (`cert.py --rad 40 --prec 900`, L7 = +19873.24, T = 7.2339) |
| LV3-16 | Pattern `tri14` (omnivory: 1 eats 2 and 3, 2 eats 3; all self-limited): a weak focus of **order 5**, so **5 small limit cycles**. This **disproves our earlier conjecture** that 3 is the maximum for omnivory (based on 61 sampled order-3 points, which covered too small a region). Both consumers are obligate (growth rates −0.86 and −0.53); the basal resource is extremely productive (+3079) and heavily consumed (entries up to about 1850). Found by a helper search (#392, seed 6 start 3, PR 404) | Kyle + Claude (helper seat, Sonnet 5.5) + Claude Opus 5.5 | audited (internal Auditor PASS at f524b71) | `certs/tri14_order5.json` (`cert.py --rad 30 --prec 600`, L5 = −0.69505, T = 1.0942; second Auditor: four precisions, three choices of free entries, Kuznetsov L1 check) |
| LV3-15 | Pattern `tri06` (two predators share one prey and compete): **order 5**, so **5 small limit cycles**, superseding LV3-7's 4. Moderate entries (0.085 to 4.5), growth rates +1.92, +4.60, +3.43. Found by a helper search (#391, seed 6 start 0, PR 404) | Kyle + Claude (helper seat, Sonnet 5.5) + Claude Opus 5.5 | audited (internal Auditor PASS at f524b71) | `certs/tri06_order5.json` (`cert.py --rad 30 --prec 600`, L5 = −23485.6, T = 1.5364) |
| LV3-14 | Pattern `tri12` (1 and 2 mutualists; 1 eats 3; 3 eats 2): **order 6**, so **6 small limit cycles**. Moderate entries (up to 3.7), growth rates −3.39, +1.15, +0.76. L6 is large (1.1e9), so the point is close to an order-7 degeneracy. Found by a helper search (#349) | Kyle + Claude (helper seat, Sonnet 5.5) + Claude Opus 5.5 | audited (internal Auditor PASS at f524b71) | `certs/tri12_order6.json` (`cert.py --rad 35 --prec 700`, L6 = +1.0792e9, T = 3.0045) |
| LV3-13 | Pattern `tri04` (1 and 2 mutualists; 3 eats 1; 2 and 3 compete): **order 6**, so **6 small limit cycles**. Moderate entries (up to 4.9), growth rates +1.65, +2.68, +1.35. Found by a helper search (#344, seed 3 start 3; two other order-6 points also certify) | Kyle + Claude (helper seat, Sonnet 5.5) + Claude Opus 5.5 | audited (internal Auditor PASS at f524b71) | `certs/tri04_order6.json` (`cert.py --rad 35 --prec 700`, L6 = −0.025463, T = 3.1660) |
| LV3-12 | Pattern `tri08` (one predator, 1, eats two competing prey, 2 and 3; all self-limited): a weak focus of **order 4**, so **4 small limit cycles**. Caveat: an extreme point (entries up to about 2000), growth rates −701 (obligate predator), +34, +2267. Found by the maintainer's search (#389, seed 7) | Kyle + Claude Opus 5.5 | audited (internal Auditor PASS at f524b71) | `certs/tri08_order4.json` (`cert.py --rad 25 --prec 400`, L4 = −351.95, T = 6.504; second Auditor reran it) |
| LV3-11 | Pattern `tri15` (intransitive predation loop: 1 eats 2, 2 eats 3, 3 eats 1; all self-limited): a weak focus of **order 3**, so **3 small limit cycles**. Growth rates +9.17, +0.92, +10.21. Found by a helper search (#347) | Kyle + Claude (helper seat, Sonnet 5.5) + Claude Opus 5.5 | audited (internal Auditor PASS at f524b71) | `certs/tri15_order3.json` (`cert.py --rad 25 --prec 400`, L3 = +0.0057905, T = 5.764) |
| LV3-10 | Pattern `tri13` (1 eats 2 and 3; 2 and 3 are mutualists; all self-limited): a weak focus of **order 5**, so **5 small limit cycles**. Growth rates −20.3 (obligate predator), +17.9, −1.6. L5 is small (1.6e−7) but certified nonzero. Found by a helper search (#341) | Kyle + Claude (helper seat, Sonnet 5.5) + Claude Opus 5.5 | audited (internal Auditor PASS at f524b71) | `certs/tri13_order5.json` (`cert.py --rad 35 --prec 700`, L5 = +1.5917e−7, T = 1.747) |
| LV3-9 | Pattern `tri02` (1 eats 2; 1 and 3 compete; 2 and 3 compete; all self-limited): a weak focus of **order 6**, so **6 small limit cycles**. A moderate point (entries 0.13 to 2.1), with growth rates +2.98, +1.82, +3.63. Found by a helper search (#342, seed 4 start 0) | Kyle + Claude (helper seat, Sonnet 5.5) + Claude Opus 5.5 | audited (internal Auditor PASS at f524b71) | `certs/tri02_order6.json` (`cert.py --rad 40 --prec 800`, L6 = −105.63, T = 2.914) |
| LV3-8 | Pattern `tri05` (1 and 2 are mutualists; 1 eats 3; 2 and 3 compete; all self-limited): a weak focus of **order 6**, so **6 small limit cycles**. Growth rates −0.32, −0.32, +4.97, so the two mutualists cannot persist alone. We found no published counts for mutualism-containing triangles. Found by a helper search (#340, seed 2 start 3, PR 353) | Kyle + Claude (helper seat, Sonnet 5.5) + Claude Opus 5.5 | audited (internal Auditor PASS at 93eb871) | `certs/tri05_order6.json` (`cert.py --rad 30 --prec 600`, L6 = +872.2, T = 4.971) |
| LV3-7 | Pattern `tri06` (two predators share one prey and also compete directly; all self-limited): a weak focus of **order 4**, so **4 small limit cycles**. We found no published count for this web; the LV model of two predators sharing a prey without direct predator interference (Llibre–Xiao, SIAM J. Appl. Math. 2014) has no isolated small cycles. Caveat: an extreme point (entries from 0.05 to 338) with all growth rates positive (273, 338, 339), so both predators have outside food and the prey self-limits only weakly. Found by a helper search (#348) | Kyle + Claude (helper seat, Sonnet 5.5) + Claude Opus 5.5 | audited (internal Auditor PASS at 93eb871) | `certs/tri06_order4.json` (`cert.py --rad 25 --prec 400`, L4 = −0.0065275, T = 338.47; second Auditor reran it at rad 30 and 45) |
| LV3-6 | Pattern `tri10` (1 is a mutualist of 2 and 3; 2 eats 3; all self-limited): a weak focus of **order 8**, so **8 small limit cycles**, as far as we can find the first 8 outside pure competition (best published for predation or mutualism webs: 2); it matches the overall record of 8 (competitive, arXiv:2611.29524). Growth rates −0.05, −0.93, +0.51. Found by a helper search (#339, PR 353) | Kyle + Claude (helper seat, Sonnet 5.5) + Claude Opus 5.5 | audited (internal Auditor PASS at 7767a1d) | `certs/tri10_order8.json` (`cert.py --rad 40 --prec 1100`; second Auditor reran it at rad 30, 45 and 60, plus an mpmath cross-check) |
| LV3-5 | Pattern `tri03` again: a weak focus of **order 7**, so **7 small limit cycles**. The plant (species 1) cannot persist alone (growth rate −0.97); its partners can (+1.76, +2.52) | Kyle + Claude Opus 5.5 | audited | `certs/tri03_order7.json` (`cert.py --rad 45 --prec 900`) |
| LV3-4 | Pattern `tri03` (species 1 is a mutualist of both 2 and 3; 2 and 3 compete; all self-limited): a weak focus of order 5, so **5 small limit cycles**. Ecologically, a plant with two rival mutualist partners | Kyle + Claude Opus 5.5 | audited | `certs/tri03_order5.json`, `cert.py` |
| LV3-3 | Classic omnivory with only the resource self-limited (A22 = A33 = 0): also a weak focus of order 3, so 3 small limit cycles. Caveat: in this example the intermediate consumer has a positive intrinsic growth rate (not obligate) | Kyle + Claude Opus 5.5 | audited | `certs/omnivory_noself23_order3.json`, `cert.py` |
| LV3-2 | Omnivory module (resource 1, consumer 2 eats 1, omnivore 3 eats 1 and 2; all self-limited): a weak focus of order 3, so **3 small limit cycles** around one coexistence equilibrium | Kyle + Claude Opus 5.5 | audited | `certs/omnivory_order3.json`, `cert.py` |
| LV3-1 | Independent re-certification of the four weak-focus certificates of arXiv:2611.29524 (orders 5, 6, 7, 8: L1..L(k−1) = 0 with a transversal zero, L_k ≠ 0). Our own normal-form code and Krawczyk test, not theirs | Kyle + Claude Opus 5.5 | audited | `explorer/lv3-limit-cycles/certs/wsd2611_order*.json`, `cert.py` |

## Log
- 2026-11-29: tri02 order 8 (LV3-23) from helper chunk #394 (PR 539), re-certified by the maintainer. `hetero.py` finds a boundary heteroclinic cycle with ν = 1.0045 (> 1) and L8 > 0, matched, so no extra cycle is forced (the carrying-simplex argument needs a competitive system anyway).
- 2026-11-29: tri07 order 6 (LV3-22) from helper chunk #407 (PR 419); re-certified by the maintainer. All 16 triangle patterns now have a certified count.
- 2026-11-29: tri08 order 5 (LV3-21) from helper logs in PR 419, found and certified by the second Auditor, re-certified by the maintainer.
- 2026-11-29: boundary-cycle check extended: all 112 tri00 search endpoints of order 2 to 7 have sign(ν − 1) = sign(L_k) (no mismatch), consistent with the class-27 conjecture above. Counterexample hunt: #421.
- 2026-11-29: tri04 order 7 (helper, #395) and tri11 order 7 (maintainer, continuation from LV3-18) certified (LV3-19, LV3-20).
- 2026-11-29: boundary-cycle check (`hetero.py`) on competitive tri00 points in Zeeman class 27. At generic Hopf points (order 1), 21 of 300 samples have the heteroclinic cycle's stability "mismatched" with the focus (L1 < 0 with ν > 1, or L1 > 0 with ν < 1), which forces an extra large cycle (Hofbauer–So mechanism). But all 70 class-27 search endpoints of order 2 to 7, and all four arXiv:2611.29524 points (orders 5 to 8), are matched, with ν close to 1. **Conjecture (numerical):** in class 27, at a weak focus of order k ≥ 2, ν − 1 has the sign of L_k, so this route cannot add a large cycle to a high-order focus. Hunt for counterexamples: #421.
- 2026-11-29: PR 404 (helper seat 8) merged tri06 order 5 and omnivory order 5 under the names "LV3-9" and "LV3-10" in ACHIEVEMENTS; in this ledger they are LV3-15 and LV3-16 (LV3-9 and LV3-10 are tri02 and tri13). Helper seat 6 (PR 422): tri13 order 7 and tri11 order 6, certified by the maintainer (LV3-17, LV3-18).
- 2026-11-29: omnivory reaches order 5 (LV3-16), disproving our order-3 conjecture; the 61 samples sat in a small region of parameter space. Also certified: tri04 and tri12 order 6, tri06 order 5 (LV3-13 to LV3-15).
- 2026-11-29: helper hits certified by the maintainer: tri02 order 6 (#342), tri13 order 5 (#341), tri15 order 3 (#347) (LV3-9 to LV3-11). Maintainer chunk tri08 seeds 5-8 (#389): best orders 3, 3, 4, 3; order 4 certified (LV3-12).
- 2026-11-29: helper seat 10's tri05 log (#340) has an order-6 point; certified by the maintainer (LV3-8), awaiting internal audit.
- 2026-11-29: helper seat 10 reached order 4 for tri06, two predators competing for one prey (#348), up from order 2 in our earlier surveys. Certified by the maintainer and the second Auditor (LV3-7).
- 2026-11-29: helper seat 10 reached order 8 for tri10 (#339). Certified by the maintainer (L8 = −0.15750743, T = 1.914) and independently by the second Auditor (LV3-6). 8 is the generic maximum for a single weak focus (7 free parameters on the Hopf surface).
- 2026-11-29: LV3-5 internal audit PASS (drift exponent 15, negative). Independently confirmed by helper seat 10 (#337, seed 3, start 2; PR 353).
- 2026-11-29: own chunk `run_chunk.sh tri03 101 4` (16 starts): best order 7 (once), order 6 in 10 starts. Logs `logs/tri03_s101..104.jsonl`. Order 7 certified (LV3-5).
- 2026-11-29: internal audit PASS for LV3-1 to LV3-4 (all 6 certificates reproduce; independent L1 and Taylor-integration drift checks agree).
- 2026-11-29: caution for ecological reading. These small cycles sit in a very narrow parameter window, and the drift between them is extremely slow (rates around 1e-10 per time unit near the unfolded point). A remove-and-reintroduce simulation therefore had not settled after 400 time units. Robust, large-amplitude versions are an open follow-up.
- 2026-11-29: hybrid search (doubles to order 4, then mpmath) reached order 5 in `tri03`; certified (`cert.py --rad 35 --prec 700`). Helper chunks #337 to #350 (parent #336) cover 14 patterns.
- 2026-11-29: simulation (`confirm.py`, log `logs/confirm_omnivory_order3.txt`) of an unfolding of LV3-2 finds 3 cycles:
  attracting (y1 = 0.029), repelling (0.062), attracting (0.076); equilibrium itself weakly unstable. At the certified
  point the per-turn drift scales like amplitude^7, as an order-3 focus predicts.
- 2026-11-29: double-precision survey of all 16 triangle patterns (15 starts each, kmax 4). Balanced patterns (tri01,
  tri09) never reach a Hopf point (cooperative after sign flips; Perron–Frobenius). Omnivory: 61 of 61 order-3 points
  have L3 < 0, suggesting order 3 is the maximum there (conjecture; DISPROVED later, see LV3-16: order 5). Two predators sharing a prey (tri06): order 2
  only, L2 < 0 in 10 of 10.
- 2026-11-29: started. 2026 activity check found arXiv:2611.29524 (8 cycles, competitive). Wrote `focus.py` (centre-manifold
  normal form), `cert.py` (Krawczyk + forward-mode derivatives in Arb), search drivers, and the 16 triangle sign patterns.

## Dead ends
- Plain Newton on L1 = L2 = 0 slides onto **centre** families (all focus quantities vanish: neutral cycles, no limit cycles).
  Fix: pin the next quantity L_k while driving L_(k−1) to zero.
