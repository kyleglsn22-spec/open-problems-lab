---
problem: Reintroduction window (how long can a species be absent before reintroduction fails?)
source: ledger/shortlist.md, ecology hard list, rank 1 (raised by the lab owner)
lean_statement: none yet
status: active
---

# Reintroduction window

## Statement
A species that maintains its own habitat (browsing, dams, burrows, kelp) is removed from a community. While it is
gone its habitat decays slowly. After an absence T, x0 individuals are released. For which T does the species
re-establish, and does the community return to its prior state? Model: Lotka–Volterra populations (fast) plus one
habitat variable h (slow, relative rate eps); see `explorer/reintroduction/README.md`.

Questions:
1. A formula for the critical absence time T* in terms of eps, release size and the web's parameters.
2. Is the set of absence times that work always an interval [0, T*)? (A counterexample is a "second window".)
3. When the species does come back, does the community always return to its prior state?

## Known results
| Result | Reference | Checked by us? |
| --- | --- | --- |
| Longer delay before reintroduction raises the chance of further species loss (simulated niche-model food webs) | Byrne & Pitchford, Bioscience Horizons 9 (2016) hzw009 | read abstract only |
| Rate-induced tipping to extinction in moving or changing habitats | arXiv 2603.06808, 2610.12319, 2601.20128 (2026) | no |
| Slow passage through a bifurcation, delayed loss of stability, entry–exit function | classical (Neishtadt; Benoît; De Maesschalck) | basis of RW-1 |

No closed formula for a critical absence time was found in a 2026 search (2026-11-29).

## Claims
| ID | Claim | Author (person + AI/model) | Status | Evidence |
| --- | --- | --- | --- | --- |
| RW-1 | One-species model: release after absence T succeeds iff `integral_{h_s}^{h_T} lambda(h)/h dh >= eps ln(x_s/x0)` (h_s, x_s = rebuild-threshold saddle), to leading order as x0 -> 0. Small-eps form `T* ≈ (1/eps) ln(h*/h_s) - ln(x_s/x0)/lambda(h_s)` | Kyle + Claude Opus 5.5 | conjecture (numerical: one species within 1 to 3 % of simulation for eps 0.001 to 0.05, release sizes e^-6 to e^-24; 3-species webs with the residents' settled state, 580 random webs over 20 patterns: median error 4 %, 90th percentile 31 %, versus 116 % median error for the naive break-even rule) | `scalar.py`, `window_formula.py` |
| RW-1a | **Theorem (one species).** With release size `x0 = exp(-theta/eps)`, for all small `eps` a release at habitat `h_T` succeeds if `h_T > h_s` and `G(h_T) = a ln(h_T/h_s) + b (h_T - h_s) > theta`, and fails if `h_T <= h_s` or `G(h_T) < theta`. Hence `eps T* -> tau*(theta)` | Kyle + Claude Opus 5.5 | draft (written proof, awaiting in-house audit) | [proof](reintroduction-window-proof.md), `theorem_check.py` |
| RW-2 | Second windows exist: in `path_C_eats` with species 1 removed (weak self-limitation, seed 1, model 19) releases at T = 22.5 and 25 return the community to its prior state while T = 23.5 and 24 fail; same with a 1e-6 quasi-extinction floor | Kyle + Claude Opus 5.5 | audited (numerical; independently rechecked by the third Auditor with scipy LSODA and absorbing extinction at 1e-12 and 1e-6, PR #748; not interval-certified) | `lv3reintro.py selftest` |
| RW-3 | Second windows also occur with the lab's usual (standard) self-limitation, in 6 of 2,345 random webs of a maintainer survey: two plain second windows (tri13 with species 1 removed, the predation loop tri15 with species 3 removed) and four where the late window ends in an alternative community state (omnivory tri14, tri15, path_C_eaten twice) | Kyle + Claude Opus 5.5 | audited (numerical; all six re-verified with scanner v7 and independently by the third Auditor with scipy LSODA and absorbing extinction, at floors 1e-12 and 1e-6, PR #795. The existence of each second window is robust, but its exact absence times shift with the extinction threshold) | `logs/survey_s2_std_hits.jsonl`, `logs/survey_s2_std_hits_recheck_v7.jsonl`, `recheck_hits.py` |

Status is one of: conjecture, draft, Lean-checked, audited, refuted.

## Log
Newest first.

- 2026-11-29: RW-1a, a written proof of the one-species deadline formula at leading order. It uses two forward-invariant trapping regions (success region V above and right of the saddle; failure region D below the habitat nullcline), a Dulac function, and comparison bounds for the rare phase. No slow-manifold theory needed. The 3-species version stays a conjecture.

- 2026-11-29: PR #748 merged (scanner v7, audit pass). Maintainer survey seed 2 (standard self-limitation, 2,345 webs over all 20 patterns x 3 removed species): outcome shapes RF 1,887, F 207, RAF 205 (species returns but the community ends elsewhere), 6 second windows (RW-3). The RAF shape is common: a late but successful reintroduction often fails to restore the prior community.

- 2026-11-29: Problem opened. One-species formula found; first form (threshold = break-even habitat h_c) was
  wrong by up to 7 % at small eps; the correct threshold is the rebuild saddle h_s. 3-species scanner over all 20
  web patterns; first second window found. Helper chunks #756 to #778 (parent #753), weak self-limitation mode.

## Dead ends
- Classifying outcomes after a fixed horizon: slow returns (long transients) looked like alternative states. Fixed
  by extending integration while the community is still moving.
- Parameter sets where habitat feedback makes the prior state itself unstable (a saddle in 4-D) are excluded; they
  drift to collapse even without removal.
