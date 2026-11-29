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
| Omnivory (intraguild predation): 2 small limit cycles | Qual. Theory Dyn. Syst. 2019, "Hopf bifurcations in a predator–prey model with an omnivore" | not read (paywalled) |

## Module map (best certified count per interaction pattern)
These are the most small limit cycles certified around one coexistence point for each of the 16 triangle patterns (taken up to relabelling). Every number is a **lower bound** on that pattern's maximum. A single weak focus can give at most 8, since 7 free parameters remain on the Hopf surface. Exceeding 8 would need a different mechanism. Search status lives in parent issue #336.

| Pattern | Ecology | Best count | Source | Search status |
| --- | --- | --- | --- | --- |
| `tri00` | three competitors | 8 | arXiv:2611.29524 (re-certified, LV3-1) | control (#350) |
| `tri10` | 1 mutualist of 2 and 3; 2 eats 3 | **8** | LV3-6 | #339, #362 |
| `tri03` | 1 mutualist of 2 and 3; 2 and 3 compete | **7** | LV3-5 | #337, #359 |
| `tri05` | 1 and 2 mutualists; 1 eats 3; 2 and 3 compete | **6** | LV3-8 | #340, #390 |
| `tri06` | two predators (1, 3) share prey 2 and compete | **5** | LV3-10 | Omnivory (`tri14`): a weak focus of **order 5** (L5 = −0.695), so **5 small limit cycles**, refuting the earlier "order 3 is the maximum" guess. Found by helper seat 8 (#392, seed 6 start 3). Caveat: extreme point, entries 0.03 to 1853; both predators are obligate (growth rates −0.86, −0.53) and the basal species has growth rate +3079 | Kyle + Claude (helper seat 8, Sonnet 5.5) | audited (second Auditor: `cert.py` at four settings up to rad 80/prec 2500, other free-entry choices, independent Lyapunov-coefficient check; PR 404) | `certs/tri14_order5_cand.json` (`cert.py --rad 25 --prec 500`, output in `certs/tri14_order5_cert_output.json`) |
| LV3-9 | #348, #391 |
| `tri14` | omnivory: 1 eats 2 and 3; 2 eats 3 | **5** (was 3) | LV3-10 | #346, #392 |
| `tri15` | predation loop: 1 eats 2, 2 eats 3, 3 eats 1 | 3 (numerical, not yet certified) | helper logs | #347, #393 |
| `tri02` | 1 eats 2; 1 and 3 compete; 2 and 3 compete | open | | #342, #394 |
| `tri04` | 1 and 2 mutualists; 3 eats 1; 2 and 3 compete | open | | #344, #395 |
| `tri07` | 1 eats 2; 1 and 3 compete; 2 eats 3 | open | | #345, #396 |
| `tri08` | one predator (1), two competing prey | open | | #388, #389 |
| `tri11` | 1 and 2 mutualists; both eat 3 | **6** | LV3-12 | #343, #397 |
| `tri12` | 1 and 2 mutualists; 1 eats 3; 3 eats 2 | open | | #349, #398 |
| `tri13` | 1 eats 2 and 3; 2 and 3 mutualists | **7** | LV3-11 | #341, #399 |
| `tri01`, `tri09` | balanced (all mutualist, or equivalent after sign flips) | 0 small cycles | no Hopf point (Perron–Frobenius) | done |

## Claims
| ID | Claim | Author (person + AI/model) | Status | Evidence |
| --- | --- | --- | --- | --- |
| LV3-1 | Independent re-certification of the four weak-focus certificates of arXiv:2611.29524 (orders 5, 6, 7, 8: L1..L(k−1) = 0 with a transversal zero, L_k ≠ 0). Our own normal-form code and Krawczyk test, not theirs | Kyle + Claude Opus 5.5 | audited | `explorer/lv3-limit-cycles/certs/wsd2611_order*.json`, `cert.py` |
| LV3-3 | Classic omnivory with only the resource self-limited (A22 = A33 = 0): also a weak focus of order 3, so 3 small limit cycles. Caveat: in this example the intermediate consumer has a positive intrinsic growth rate (not obligate) | Kyle + Claude Opus 5.5 | audited | `certs/omnivory_noself23_order3.json`, `cert.py` |
| LV3-8 | Pattern `tri05` (1 and 2 are mutualists; 1 eats 3; 2 and 3 compete; all self-limited): a weak focus of **order 6**, so **6 small limit cycles**. Growth rates −0.32, −0.32, +4.97, so the two mutualists cannot persist alone. We found no published counts for mutualism-containing triangles. Found by a helper search (#340, seed 2 start 3, PR 353) | Kyle + Claude (helper seat, Sonnet 5.5) + Claude Opus 5.5 | audited (internal Auditor PASS at 93eb871) | `certs/tri05_order6.json` (`cert.py --rad 30 --prec 600`, L6 = +872.2, T = 4.971) |
| LV3-9 | Pattern `tri06` again: a weak focus of **order 5** (L5 = −23485.6), so **5 small limit cycles**, one more than LV3-7. Found by helper seat 8 (#391, seed 6 start 0); same extreme-point caveat as LV3-7 is likely (not checked) | Kyle + Claude (helper seat 8, Sonnet 5.5) | audited (second Auditor reran `cert.py` at rad 30/prec 600 and rad 45/prec 1000, PR 404) | `certs/tri06_order5_cand.json` (`cert.py --rad 25 --prec 500`, output in `certs/tri06_order5_cert_output.json`) |
| LV3-11 | Pattern `tri13` (1 eats 2 and 3; 2 and 3 are mutualists; all self-limited except as the pattern requires): a weak focus of **order 7**, so **7 small limit cycles**. L7 = +19873.24; growth rates −4.14, −5.60, +4.40, so only species 3 has outside food. Found by a helper search (#399, seed 8 start 2, PR 422) | Kyle + Claude (helper seat 6, Sonnet 5.5) | audited (second Auditor reran `cert.py` at rad 30/prec 600 and rad 45/prec 1000, PR 422; we reran at rad 30/prec 600) | `certs/tri13_order7.json` |
| LV3-12 | Pattern `tri11` (1 and 2 are mutualists; both eat 3): a weak focus of **order 6**, so **6 small limit cycles**. L6 = −9.86e−9 is tiny but the enclosure excludes 0 by 11 orders of magnitude; it sits near an order-7 point, so a follow-up search is worthwhile. Growth rates −3.04, −16.38, +16.90. Found by a helper search (#397, seed 5 start 3, PR 422) | Kyle + Claude (helper seat 6, Sonnet 5.5) | audited (second Auditor, PR 422; we reran at rad 30/prec 600) | `certs/tri11_order6.json` |
| LV3-7 | Pattern `tri06` (two predators share one prey and also compete directly; all self-limited): a weak focus of **order 4**, so **4 small limit cycles**. We found no published count for this web; the LV model of two predators sharing a prey without direct predator interference (Llibre–Xiao, SIAM J. Appl. Math. 2014) has no isolated small cycles. Caveat: an extreme point (entries from 0.05 to 338) with all growth rates positive (273, 338, 339), so both predators have outside food and the prey self-limits only weakly. Found by a helper search (#348) | Kyle + Claude (helper seat, Sonnet 5.5) + Claude Opus 5.5 | audited (internal Auditor PASS at 93eb871) | `certs/tri06_order4.json` (`cert.py --rad 25 --prec 400`, L4 = −0.0065275, T = 338.47; second Auditor reran it at rad 30 and 45) |
| LV3-6 | Pattern `tri10` (1 is a mutualist of 2 and 3; 2 eats 3; all self-limited): a weak focus of **order 8**, so **8 small limit cycles**, as far as we can find the first 8 outside pure competition (best published for predation or mutualism webs: 2); it matches the overall record of 8 (competitive, arXiv:2611.29524). Growth rates −0.05, −0.93, +0.51. Found by a helper search (#339, PR 353) | Kyle + Claude (helper seat, Sonnet 5.5) + Claude Opus 5.5 | audited (internal Auditor PASS at 7767a1d) | `certs/tri10_order8.json` (`cert.py --rad 40 --prec 1100`; second Auditor reran it at rad 30, 45 and 60, plus an mpmath cross-check) |
| LV3-5 | Pattern `tri03` again: a weak focus of **order 7**, so **7 small limit cycles**. The plant (species 1) cannot persist alone (growth rate −0.97); its partners can (+1.76, +2.52) | Kyle + Claude Opus 5.5 | audited | `certs/tri03_order7.json` (`cert.py --rad 45 --prec 900`) |
| LV3-4 | Pattern `tri03` (species 1 is a mutualist of both 2 and 3; 2 and 3 compete; all self-limited): a weak focus of order 5, so **5 small limit cycles**. Ecologically, a plant with two rival mutualist partners | Kyle + Claude Opus 5.5 | audited | `certs/tri03_order5.json`, `cert.py` |
| LV3-2 | Omnivory module (resource 1, consumer 2 eats 1, omnivore 3 eats 1 and 2; all self-limited): a weak focus of order 3, so **3 small limit cycles** around one coexistence equilibrium | Kyle + Claude Opus 5.5 | audited | `certs/omnivory_order3.json`, `cert.py` |

## Log
- 2026-11-29: helper seat 8 reached order 5 for omnivory tri14 (#392), up from 3 (LV3-10), refuting the order-3-maximum guess. Extreme-point caveat as in the row.
- 2026-11-29: helper seat 8 reached order 5 for tri06 (#391), up from 4 (LV3-9); also tri05 seeds 5-8 (#390) best 6, no gain. Certified by seat 8 and the second Auditor.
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
  have L3 < 0, suggesting order 3 was the maximum there (conjecture, refuted by LV3-10: order 5). Two predators sharing a prey (tri06): order 2
  only, L2 < 0 in 10 of 10.
- 2026-11-29: started. 2026 activity check found arXiv:2611.29524 (8 cycles, competitive). Wrote `focus.py` (centre-manifold
  normal form), `cert.py` (Krawczyk + forward-mode derivatives in Arb), search drivers, and the 16 triangle sign patterns.

## Dead ends
- Plain Newton on L1 = L2 = 0 slides onto **centre** families (all focus quantities vanish: neutral cycles, no limit cycles).
  Fix: pin the next quantity L_k while driving L_(k−1) to zero.
