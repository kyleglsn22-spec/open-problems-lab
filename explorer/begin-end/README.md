# Begin–End conjecture: smallest counterexample search

Scripts behind BE-1 (`Lab/BeginEnd/Main.lean`, ledger `ledger/begin-end-conjecture.md`).
Needs `python-sat` and `networkx`.

- `sat.py n alpha` — CEGAR search with CaDiCaL. Variables are the arcs of a digraph on
  `n` vertices with `S = {0, …, alpha-1}` a maximum stable set (every `alpha+1` vertices
  span an edge). Clauses forbid every induced blocking odd cycle (all lengths, digons
  allowed). Each SAT model is tested for an `S`-BE path partition; if one exists, a clause
  forbidding that set of arcs is added. UNSAT means no digraph on `n` vertices without an
  induced blocking odd cycle fails the BE-property at a maximum stable set of size `alpha`.
  `python3 sat.py n alpha nob` drops the cycle clauses (sanity check: blocking cycles appear).
- `search.py` — independent brute force over undirected graphs (networkx atlas) and all
  super-orientations; also the helper functions used by `verify.py`. Used to recheck n = 7, alpha = 3.
- `verify.py` — independent check of the counterexample `D8`: stability number, all
  maximum stable sets, all induced odd cycles, and that every proper induced subdigraph
  has the BE-property (so `D8` is a minimal counterexample).
- `fcheck.py` — the finite "successor map" check used in the Lean proof, in Python.

Results (2026-11-30):

| n | alpha | result |
| --- | --- | --- |
| ≤ 7 | all | UNSAT (no counterexample) |
| 8 | 2, 4, 5 | UNSAT |
| 8 | 3 | counterexample `D8` |
| 8 | 3, digons forbidden | UNSAT |

`D8` arcs: 0→4, 0→5, 1→7, 2→4, 2→5, 3→1, 3→7, 4→0, 4→1, 4→2, 6→2, 6→3, 7→3, 7→5
(digons 0↔4, 2↔4, 3↔7); `S = {0, 1, 2}`.
