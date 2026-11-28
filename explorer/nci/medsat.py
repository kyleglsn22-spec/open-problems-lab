"""Search for a marking of F_p^2 with no admissible set T, 2p <= |T| <= 4p-2 (Wilhelm 2608.27416, Lemma 4.2).

usage: python3 medsat.py p [w] [seed] [timeout_s]
w defaults to the least w with C(w,2) >= p-1 (enough marked pairs to build the lattice P_{p,m}).
Prints SAT (an admissible medium set exists, marking fails) or UNSAT (marking works).
"""
import sys, random, itertools, time
from pysat.formula import CNF
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153

def lines(p):
    L = []
    for a in range(p):
        for b in range(p):
            L.append([(x, (a * x + b) % p) for x in range(p)])
    for c in range(p):
        L.append([(c, y) for y in range(p)])
    return L

def wmin(p):
    w = 2
    while w * (w - 1) // 2 < p - 1:
        w += 1
    return w

def build(p, mark, lo, hi):
    var = lambda q: q[0] * p + q[1] + 1
    cnf = CNF()
    for l, m in zip(lines(p), mark):
        ms = [var(q) for q in l if q in m]
        us = [var(q) for q in l if q not in m]
        for u, v in itertools.combinations(us, 2):
            cnf.append([-u, -v] + ms)
    xs = list(range(1, p * p + 1))
    top = p * p
    for enc in (CardEnc.atleast(xs, bound=lo, top_id=top, encoding=EncType.seqcounter),):
        cnf.extend(enc.clauses); top = max(top, enc.nv)
    enc = CardEnc.atmost(xs, bound=hi, top_id=top, encoding=EncType.seqcounter)
    cnf.extend(enc.clauses)
    return cnf

def random_marking(p, w, rng):
    return [set(rng.sample(l, w)) for l in lines(p)]

if __name__ == '__main__':
    p = int(sys.argv[1])
    w = int(sys.argv[2]) if len(sys.argv) > 2 and sys.argv[2] != '-' else wmin(p)
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    rng = random.Random(seed)
    mark = random_marking(p, w, rng)
    cnf = build(p, mark, 2 * p, 4 * p - 2)
    t = time.time()
    with Cadical153(bootstrap_with=cnf.clauses) as s:
        r = s.solve()
        if r:
            T = [v - 1 for v in s.get_model()[:p * p] if v > 0]
            print(f"p={p} w={w} seed={seed} SAT |T|={len(T)} {time.time()-t:.1f}s")
        else:
            print(f"p={p} w={w} seed={seed} UNSAT {time.time()-t:.1f}s")
