"""Realisability of a pendant H10 hanging off a centre line f, with its leaf 7 on an edge {7, x, w} where x has degree 3
(the 24 failing (gadget, f) cases of PR 283, section 5). Smallest version: all outside vertices are new and distinct:
edge {7,10,11}, x = 10 with two more edges {10,12,13}, {10,14,15}, and one outside edge {v, new, new} at each vertex v of f.
Uses one working middle assignment of the gadget (from realise_unordered) and tries all middle choices for the 6 new edges.
Usage: python3 glue_h10.py"""
import itertools, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from realise_unordered import gadget, realisations, try_middles, F7L, is45

def orient(e, mid):
    a, c = [v for v in e if v != mid]; return (a, mid, c)

tot = 0; ok = 0
for l in range(5):
    for a in F7L[l]:
        for b in F7L[l]:
            if a == b: continue
            G = gadget(l, a, b)
            rG = realisations(10, G)
            for f in G:
                if set(f) & {7, 8, 9}: continue
                rest = [g for g in G if g != f and g != (7, 8, 9)]
                if any(all(set(T) & set(g) for g in rest) for T in itertools.combinations(range(10), 2)): continue
                tot += 1
                new = [(7, 10, 11), (10, 12, 13), (10, 14, 15)]; nxt = 16
                for v in f: new.append((v, nxt, nxt + 1)); nxt += 2
                n = nxt; found = None
                for oriG, _ in rG[:20]:
                    for mids in itertools.product(*[range(3) for _ in new]):
                        ori = oriG + [orient(e, e[k]) for e, k in zip(new, mids)]
                        X = try_middles(n, ori)
                        if X is not None and is45(X): found = X; break
                    if found: break
                ok += found is not None
                print("gadget l=%d a=%d b=%d f=%s: %s" % (l, a, b, f, ("REALISABLE " + str(sorted(found))) if found else "no realisation found"), flush=True)
print("cases", tot, "realisable", ok)
