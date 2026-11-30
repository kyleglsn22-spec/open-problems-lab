"""A′ check at a large tight cell: enumerate cell (n, m, τ, D) with the audited engine, then list the classes that
avoid Q8 and test each for realisability.
Usage: CELLS=<dir> EXT=../cell25/ext python3 tight_big.py n m t D"""
import sys, os
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, "..", "cell25"))
import engine
from fastsub import contains_fast
from tight import Q8, realisable
n, m, t, D = map(int, sys.argv[1:5]); engine.CELLS = os.environ.get("CELLS", engine.CELLS)
cls = engine.cell(n, m, t, D); free = []
for E in cls:
    E = [tuple(sorted(e)) for e in E]
    if not contains_fast(E, Q8): free.append(E)
real = 0
for E in free:
    r = realisable(n, E); real += r is not None
    print("Q8-FREE", "REAL" if r else "NOT-REAL", " ".join("%d.%d.%d" % e for e in E), flush=True)
print("cell", (n, m, t, D), len(cls), "classes;", len(cls) - len(free), "contain Q8;", len(free), "Q8-free;", real, "realisable")
