"""Try windows [k, 2k-2] (any k works in Wilhelm's Lemma 4.2 argument) for a random marking.
usage: python3 win.py p k [seed] [w]"""
import sys, random, time, collections
from medsat import lines, wmin, build, random_marking
from pysat.solvers import Cadical153
p, k = int(sys.argv[1]), int(sys.argv[2])
seed = int(sys.argv[3]) if len(sys.argv) > 3 else 0
w = int(sys.argv[4]) if len(sys.argv) > 4 else wmin(p)
mark = random_marking(p, w, random.Random(seed))
cnf = build(p, mark, k, 2 * k - 2)
t = time.time()
with Cadical153(bootstrap_with=cnf.clauses) as s:
    r = s.solve()
    if r:
        T = {(v - 1) // p * 0 + (v - 1) for v in s.get_model()[:p * p] if v > 0}
        T = {(v // p, v % p) for v in T}
        h = collections.Counter(len(T & set(l)) for l in lines(p))
        print(f"p={p} w={w} k={k} seed={seed} SAT |T|={len(T)} traces={sorted(h.items())} {time.time()-t:.1f}s")
    else:
        print(f"p={p} w={w} k={k} seed={seed} UNSAT {time.time()-t:.1f}s")
