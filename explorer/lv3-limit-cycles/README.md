# Limit cycles in 3-species Lotka–Volterra communities

How many self-sustained oscillations (limit cycles) can a community of three species have under Lotka–Volterra
dynamics? This is a Hilbert 16th-type question. Two species never have limit cycles. Three competitors can have at
least 8 (claimed by arXiv:2611.29524, November 2026). We ask the same question for each **ecological interaction
pattern**: omnivory, predator loops, mixed competition and predation, and so on. See
[`ledger/lv3-limit-cycles.md`](../../ledger/lv3-limit-cycles.md) for results and status.

## The model

Each equilibrium is moved to (1, 1, 1):

    x_i' = -x_i * sum_j A[i][j] * (x_j - 1)

`A[i][j] > 0` means species j lowers species i's per-capita growth: competition, or j eats i. `A[i][j] < 0` means j
raises i's growth: i eats j, or mutualism. The growth rates are the row sums of `A`. `patterns.py` lists the sign
patterns. All 16 triangle patterns (every pair of species interacts) are named `tri00` to `tri15` up to relabelling.
Omnivory is `tri14`, the intransitive predation loop is `tri15`, and pure competition is `tri00`.

## How small limit cycles are counted

At a Hopf point (D = S·T, S > 0, where T, S and D are the trace, the sum of the 2×2 principal minors, and the
determinant of A), the equilibrium has eigenvalues ±iω and −T. `focus.py` computes the Poincaré–Dulac normal form on
the centre manifold:

    r' = L1 r^3 + L2 r^5 + L3 r^7 + ...

with time scaled so that ω = 1. A **weak focus of order k** means L1 = … = L(k−1) = 0 and L_k ≠ 0. Suppose further
that the map from the parameters to (D − S·T, L1, …, L(k−1)) has an invertible Jacobian (rank k). Then the standard
Bautin/Hopf unfolding gives **k small limit cycles** for nearby parameters: L1, …, L(k−1) are perturbed with
alternating signs, and the equilibrium is moved off the Hopf surface. All entries keep their signs, because the sign
conditions are open. arXiv:2611.29524 uses the same principle. We use D − S·T in place of the real part a of the
eigenvalue pair. Here A has eigenvalues a ± iω and T′, so the Jacobian −A has −a ± iω and −T′. This is allowed
because D − S·T = −2a((T′ + a)² + ω²), and the second factor is positive.

## Files

| File | What it does |
| --- | --- |
| `focus.py` | Focus quantities L1..Lm at a Hopf point. Generic number type: Python complex, mpmath, or Arb balls |
| `cert.py` | **Rigorous** certificate (python-flint/Arb). Krawczyk test on (D − S·T, L1..L(k−1)) in k unknown entries, with forward-mode derivatives, so the Jacobian enclosure over the box is rigorous. Also checks over the whole box that S > 0, T ≠ 0, every entry has the pattern's sign (zeros stay exactly zero), and L_k ≠ 0 |
| `search.py` | High-precision (mpmath) search. Stage k drives L(k−1) to 0 by continuation, pinning L_k when needed to avoid centre families. Resumable `--log` |
| `fast.py` | Double-precision version of the search, good up to about order 4. Used for surveys |
| `mkcand.py` | Turns a search record into a certificate candidate |
| `confirm.py` | Non-rigorous illustration: unfolds an order-k focus and finds the k cycles by simulating the ODE (Poincaré return map) |
| `certs/` | Certificate inputs: `wsd2611_order{5..8}.json` are the four matrices of arXiv:2611.29524; `omnivory*_order3.json` are ours |
| `logs/` | Search logs and simulation outputs |

## Reproduce

    pip install python-flint mpmath numpy scipy
    python3 search.py selftest                                   # SELFTEST PASS
    python3 cert.py certs/omnivory_order3.json --rad 25 --prec 400
    python3 cert.py certs/omnivory_noself23_order3.json --rad 25 --prec 400
    python3 cert.py certs/wsd2611_order5.json --rad 30 --prec 500
    python3 cert.py certs/wsd2611_order8.json --rad 60 --prec 1000
    python3 confirm.py certs/omnivory_order3.json 0.03 0.06 0.09   # about 40 min; finds 3 cycles

Each `cert.py` run prints `"certified": true` in a few seconds.

## Helper searches

Search chunks are listed in [QUEUE.md](../../QUEUE.md). One chunk is one pattern and one seed:

    python3 explorer/lv3-limit-cycles/search.py <pattern> --starts 12 --seed <S> --kmax 8 \
        --log explorer/lv3-limit-cycles/logs/<pattern>_s<S>.jsonl

A record with `"order": k` means a candidate weak focus of order k. It is not a result until `cert.py` certifies it.

**Claims are owned by the food-web thread.** Helper PRs carry only logs and certificate files. Put each hit's candidate JSON in the shared lv3 folder and comment on the issue. Do not edit the ledger, ACHIEVEMENTS, RESULTS or claim IDs; the maintainer files claims and routes them to the internal audit.
