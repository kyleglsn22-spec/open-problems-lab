# Thrackle constant (Tao row 78a): independent audit tools

These tools were written from scratch for the audit in [`ledger/thrackle-78.md`](../../ledger/thrackle-78.md). They share no code with the repository under audit.

## Files
- **`isolve.py`**: an independent SAT/CEGAR thrackleability solver (PySAT + CaDiCaL 1.9.5).
  - Usage: `python3 isolve.py SPEC MAXK TLIMIT [CUBE] [T]`, with `SPEC` one of `cycle:k`, `theta:a,b,c` or `db:p,q,s` (`s < 0` means a shared path).
  - `CUBE` fixes one combination of rotations at the vertices of degree ≥ 3; `-1` means no split.
  - `T` adds exact templates on 4- and 5-edge paths, enumerated directly on the labelled edges.
  - The environment variable `CUTLIM=400` sets the number of cuts per round.
  - Model: the order of crossings along each edge, the rotation at each crossing, and the cyclic order at each vertex. The planarisation must have Euler characteristic 2. Each cut is checked by exhaustively enumerating the completions of the subset it mentions.
- **`census.py`**: runs all 88 minimal bicycles with 13 or 14 vertices. Results are in `census_results.jsonl`.
- **`key_graphs.jsonl`**: results for the five 15- and 16-vertex graphs of Xiang's Theorem 1.2. Three of them are split into 4 rotation parts.
- **`lratck.c`**: a strict-RUP LRAT checker (about 80 lines; RAT steps are rejected). Build with `gcc -O2 -o lratck lratck.c`, run as `./lratck formula.cnf proof.lrat`.
- **`xcheck.py`**: re-solves saved CNFs with Glucose 4 and MiniSat 2.2.

## Reproduce
```
pip install python-sat
CUTLIM=400 python3 isolve.py db:8,10,-1 4 7000 0 T    # one of the 4 parts, about 30 min
python3 census.py 0 1                                 # all 88 graphs, about 5 CPU-hours
```
