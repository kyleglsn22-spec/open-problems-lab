# audit/

The in-house Auditor's independent checkers. Written from the problem definitions, not from the
provers' code. Verdicts are in `../ledger/audits.md`.

| Script | Checks | Needs |
| --- | --- | --- |
| `erdos757_check.py` | Claim 757-1 witness: (4,5) property, largest Sidon subset = 7, the 3-APs | stdlib |
| `erdos757_check_n14.py` | Claim 757-2 witness: (4,5) property, largest Sidon subset = 8, the 12 3-APs | stdlib |
| `erdos757_five_ninths.py K0 K1` | Reader's 5/9 family S_K: literal (4,5) test, largest Sidon subset by HiGHS MILP | scipy |
| `erdos757_five_ninths_transfer.py` | 5/9 family: per-copy max-plus matrix, h(S_K) = 7 + 5K bound for all K | stdlib |
| `erdos757_five_ninths_nomix.py` | 5/9 family: own "no mixing" search (no relation spans copies 2+ apart) plus brute force on S_10 | stdlib |
| `c37_own_cert.py` | Claim C37-1 with the Auditor's own 17-multiplier certificate | stdlib |
| `c37_verify_pr5_cert.py <cert.json>` | PR 5's certificate file, using the Auditor's own forms | stdlib |
| `c37_find_own_cert.py` | How the multipliers in `c37_own_cert.py` were found (LP, then rationalised) | scipy |
| `edmonds_johnson_check.py` | EJ-1..3: `z ∈ P`, the paper's slack/mod-2 closure criterion, exact CG-cut check on a box of `w`, integer-hull separation, and THM of `A₆`, `A₆⁺`, `A₇` by exact inverses | stdlib |
| `nci_check.py [--big]` | NCI-1/2: explicit marking and `d`, quadratic secant bound, window [161,320] at `p = 79`, forbidden sizes 158..231 at `p = 67`, brute-force `P_{p,𝔪}` (`p = 7, 11`, all pairs used) | stdlib |
| `nci_pg_check.py [--more]` | NCI-4: `Dl` (read from `PG/Plane.lean`) is a perfect difference set mod 3783, every point marked by exactly 12 lines, 61 pairs and 238,331 elements, moment identities on random disjoint sets, the four `tmpls` (read from `PG/Count.lean`) on all `x + y ≤ 62` and all 5,329 size pairs, brute-force cyclic `PG(2,q)` lattices (`q = 3, 5`; `7` with `--more`): meets, μ values, meets of atoms | stdlib |

Run with `python3 -I <script>`.
