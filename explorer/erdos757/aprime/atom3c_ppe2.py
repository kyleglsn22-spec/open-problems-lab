"""PPE2 is false (757-67, ATOM3C.md §8, data). For every slack-7 class L with >= 4 forced points in
results/atom3c_eq7_12.log and every split of four forced points into non-co-edged pairs {a,b}, {u,v}, build
C = L + {a, b, q} (q a new leaf) and report whether C is in Q, its slack, and whether q is exclusive with u and v
(no minimum transversal of C holds q together with u, or with v).  usage: python3 atom3c_ppe2.py"""
import itertools, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from atom3c_eq7 import inQ, tau, delete, from_log

hits = 0
for n, E, F in from_log(os.path.join(HERE, "results", "atom3c_eq7_12.log")):
    if len(F) < 4: continue
    co = lambda x, y: any(x in e and y in e for e in E)
    for a, b in itertools.combinations(F, 2):
        for u, v in itertools.combinations([x for x in F if x not in (a, b)], 2):
            if co(a, b) or co(u, v): continue
            q = n; C = list(E) + [(a, b, q)]
            if not inQ(n + 1, C): continue
            t = tau(n + 1, C); s = 3 * (n + 1) + len(C) - 9 * t
            ex = all(tau(*delete(n + 1, C, (q, x))) >= t - 1 for x in (u, v))
            print("L =", E, " leaf q on", (a, b), " pair", (u, v), " s(C) =", s, " q exclusive with both:", ex)
            hits += (s == 2 and ex)
print("PPE2 counterexamples (slack 2, q exclusive with both, q's edge avoids the pair):", hits)
