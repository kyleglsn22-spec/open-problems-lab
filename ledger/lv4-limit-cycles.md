---
problem: Small limit cycles in 4-species Lotka–Volterra food webs (local Hopf cyclicity at one coexistence point)
source: builds on ledger/lv3-limit-cycles.md; Li–Wu, Int. J. Bifurcation and Chaos (2026), doi:10.1142/S0218127426501373; Mustafa–Hussen, Baghdad Sci. J. 22 (2025)
lean_statement: none yet
status: active
---

# Small limit cycles in 4-species Lotka–Volterra food webs

## Statement
Four species with Lotka–Volterra dynamics `x_i' = x_i (r_i − Σ_j a_ij x_j)` and a fixed ecological sign pattern
(who eats whom, who competes, who helps whom). How many **small** limit cycles (self-sustained boom–bust oscillations
of small amplitude) can surround a single coexistence equilibrium? Four-species systems can be chaotic, so we only ask
the local question, counted through the weak-focus order (see `explorer/lv4-limit-cycles/README.md`).

The 3-species map gives at most 8 per pattern so far, and with 3 species 8 is the most the parameter count allows generically
from a single weak focus (7 free parameters on the Hopf surface; a heuristic, not a theorem). A fully linked 4-species web has 14 free parameters on the Hopf surface, so the
parameter count no longer caps the order at 8. **Main question: can adding a 4th species push one coexistence point
past 8 small cycles?**

## Known results (literature check 2026-11-29)
| Result | Reference | Checked by us? |
| --- | --- | --- |
| 4 competitors: boundary and interior limit cycles coexist; at least 5 limit cycles in total (second focus value + carrying simplex) | Li–Wu, IJBC 2026 | no (not read in full) |
| 4-species LV: one periodic orbit from a Hopf point, three from a zero-Hopf point (first-order averaging) | Mustafa–Hussen, Baghdad Sci. J. 2025 | no |
| 4-species LV can be chaotic | Wang–Xiao, Nonlinear Dyn. 2009; Christodoulidi et al., Physica A 2026 | – |
We found no published count of more than a few small cycles around one interior point of a 4-species LV system.

## Claims
| ID | Claim | Author (person + AI/model) | Status | Evidence |
| --- | --- | --- | --- | --- |
| LV4-4 | Web: the `tri10` module (1 is a mutualist of 2 and 3; 2 eats 3) plus a **specialist predator, 4, that eats only species 1**; all four self-limited. A weak focus of **order 10**, so **10 small limit cycles**. Only one extra link pair (11 free parameters). Order k needs k conditions (Hopf plus L1..L(k−1) = 0), so the parameter count allows order 11 generically here; this order-10 point lies on a curve (the certificate fixes one entry), and one more order may still be reachable in this web (parameter-count heuristic, not a theorem). Growth rates +0.42, −0.92 (species 2 needs its partners), +0.37, +0.11; the predator harms species 1 by 0.41 and gains 0.024 from it. Both other eigenvalues stable (c1 = 2.06, c4 = 0.098). Found by a helper search (#741, seed 1, start 5, `search4.py v1.1`) | Kyle + Claude (helper seat 26, Sonnet 5.5) + Claude Opus 5.5 | audited (PR 962: certificate reproduced, drift exponents 20.32, 20.08, 19.62) | `explorer/lv4-limit-cycles/certs/tri10_top1_order10.json` (`cert4.py --rad 45 --prec 1100` and `--rad 60 --prec 1500`, L10 = −2.11177) |
| LV4-P1 | **Prime oscillating 4-species webs.** Of the 785 four-species sign patterns (all self-limited, up to relabelling), exactly 6 are not provably calm while all four 3-species sub-webs are provably calm (balanced or predation-only forest, LV3-B2; two decoupled pairs count as calm). All 6 are square loops with no triangle and all are link-minimal (deleting any link gives a provably calm web). Three of them have a **certified order-2 weak focus** (2 small limit cycles, both other eigenvalues stable), so they are *prime*: they oscillate though no 3-species piece and no web with one link fewer can: (a) square with 1 competitive and 3 mutualistic links; (b) square with 3 competitive and 1 mutualistic link; (c) four-level food chain 1 > 4 > 2 > 3 whose top predator also eats the bottom species. Hence any oscillating 4-species web either contains a 3-species sub-web whose *pattern* can oscillate or is one of these 6 squares, and the statement "every oscillating web contains a 3-species oscillating pattern" is FALSE at 4 species. The other three squares (two predators sharing two prey; diamond, i.e. a top predator on two consumers of one resource; one-way 4-loop) **provably never start oscillating at the coexistence point**: for every choice of positive magnitudes the Hurwitz quantity H = c1c2c3 − c3² − c1²c4 is > 0 (exact sympy certificate: its 8 negative monomials are each dominated by an AM-GM pair (√m_u − √m_w)² ≥ 0 and the remaining 170 monomials are all positive; c1, c3 > 0), so the Jacobian never has a purely imaginary pair and no Hopf point or small cycle exists. They lose stability only through a real eigenvalue. (This is local: cycles far from the equilibrium are not excluded.) Unified rule seen: the three primes are exactly the squares whose loop product A_12·A_23·A_34·A_41 (taken round the square, either direction) is NEGATIVE (negative feedback loop); the three calm-looking squares have positive loop products in both directions. This matches Fiedler's structural criterion (global Hopf bifurcation from dominant feedback N-cycles: negative cycles need N ≥ 4, positive ones N ≥ 5; Fiedler, 'Global Hopf bifurcation in networks with fast feedback cycles', preprint, FU Berlin), which covers dominant loops with weak other links; our certificates are for specific full-strength webs and our minimality claim is new as far as we found | Kyle (question) + Claude Opus 5.5 | needs audit | `explorer/lv4-limit-cycles/primes4.py` (`--recert --prove`), certs in `explorer/lv4-limit-cycles/certs/primes/` (`cert4.py --rad 25 --prec 400`; L2 = −5.42e4, −6.88e5, +10.28) |
| LV4-3 | Same web as LV4-2 (`tri02` module plus a top predator, 4, that eats all three; all self-limited), at a different point: a weak focus of **order 11**, so **11 small limit cycles** around one coexistence point. All four growth rates positive (+2.64, +4.92, +4.54, +2.95); entries between 0.0087 and 4.27. The predator gains mostly from species 1 (1.23, versus 0.009 and 0.082 from species 2 and 3) and harms the prey by 0.22, 1.48, 1.35. Both other eigenvalues stable (c1 = 7.35, c4 = 35.5). Found by `climb_from.py` (seed 3, move 1: a random move along the LV4-2 order-9 set, then continuation to order 10 and 11; an order-10 point from seed 1 also exists, `logs/maint_climb9_s1.jsonl`) | Kyle + Claude Opus 5.5 | audited (internal Auditor PASS on PR 829; rad 70/prec 1800 too; independent return-map drift exponents 22.99, 23.03, 23.13 → 23 = 2·11+1, positive) | `explorer/lv4-limit-cycles/certs/tri02_top_order11.json` (`cert4.py --rad 50 --prec 1300`, L11 = 2.8585e9, about 60 s) |
| LV4-2 | Web: the `tri02` module (1 eats 2; 1 and 3 compete; 2 and 3 compete) plus a **top predator, 4, that eats all three**; all four self-limited. A weak focus of **order 9**, so **9 small limit cycles** around one coexistence point: **more than any 3-species web we know of (8)**. All four growth rates positive (+2.56, +6.64, +5.73, +2.31; the predator has other food), entries between 0.066 and 5.83; the predator gets most of its benefit from species 1 (3.36, versus 0.081 and 0.086 from species 2 and 3) but harms all three prey only lightly (0.066, 0.187, 0.157). Both other eigenvalues are stable (c1 = 10.31 > 0, c4 = 214.6 > 0), so the small cycles live on an attracting surface. Found by `search4.py` (start from the LV3-23 point, grow the predator's links, continue L8 to 0; tag `topall`, seed 0, start 0) | Kyle + Claude Opus 5.5 | audited (internal Auditor PASS on PR 729; independent Poincaré-map simulation: drift exponent → 19 = 2·9+1, positive) | `explorer/lv4-limit-cycles/certs/tri02_top_order9.json` (`cert4.py --rad 40 --prec 1000`, L9 = 146281.6, about 22 s) |
| LV4-1 | Web: the `tri02` module (1 eats 2; 1 and 3 compete; 2 and 3 compete) plus a 4th species that eats species 1 and has no other links; all four self-limited. A weak focus of **order 8**, so **8 small limit cycles**, with links of moderate strength (effect of 4 on 1: +0.271, it lowers 1's growth; effect of 1 on 4: −0.116, it raises 4's growth). Both other eigenvalues are stable. Baseline: shows the 3-species record survives in a genuine 4-species web; not yet above 8 | Kyle + Claude Opus 5.5 | audited (internal Auditor PASS on PR 729; drift exponent 16.8 ≈ 17, positive) | `explorer/lv4-limit-cycles/certs/tri02_top1_order8.json` (`cert4.py --rad 40 --prec 900`, L8 = 0.20474) |

## Tooling checks
- `selftest4.py`: the n-species focus code agrees with the 3-species code (order-5 point of arXiv:2611.29524) and, with a
  decoupled 4th species, reproduces the 3-species values at the certified `tri02` order-8 point.
- `check_l1.py`: on random coupled 4-species Hopf points, L1 agrees with Kuznetsov's first-Lyapunov-coefficient formula
  (an independent derivation) to 1e−11 or better.
- One-way links (species 4 feels the module but does not affect it, and the reverse): the 4-species L1..L8 vanish and
  L8 has the 3-species sign at the `tri02` order-8 point (`selftest4.py`). Relabelling the four species leaves the
  LV4-2 values unchanged.
- Orlando's identity `H = Π_{i<j}(λ_i + λ_j)` checked numerically on random matrices.

## Search status
Helper chunks: 4th species of a given ecological role attached to the richest 3-species modules (`run_chunk4.sh`). A hit
is order 12 or more (LV4-3 is an audited 11). See the parent issue linked in QUEUE.md.
