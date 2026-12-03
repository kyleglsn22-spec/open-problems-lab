"""Checks for ATOM3.md section 5 (Lemma STAR3; data part): the profile of the gadget G0 and of the single edge g,
and which all-degree-2 edges of the ten blocks have a pencil point (the other edges at the three points share a point)."""
import itertools, os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'slack'))
import blocks
def tau(V, E):
    for k in range(len(V) + 1):
        for T in itertools.combinations(V, k):
            if all(set(T) & e for e in E): return k
def costs(V, E, parts):
    t = tau(V, E); out = []
    for r in range(1, 4):
        for S in itertools.combinations(range(3), r):
            ext = [set(e) for e in E] + [set(parts[i]) for i in S]
            out.append(tau(V, ext) - t)
    return t, tuple(out)
# G0: y = 0 isolated, edge x1x2x3 = 123; parts {y, x_i}
V = [0, 1, 2, 3]; E = [{1, 2, 3}]
t, c = costs(V, E, [(0, 1), (0, 2), (0, 3)])
print('G0: n=4 m=1 tau=%d slack=%d c=%s delta=%d' % (t, 12 + 1 - 9 * t, c, 4 - 1))
V = [0, 1, 2]; E = [{0, 1, 2}]
t, c = costs(V, E, [(0,), (1,), (2,)])
print('g : n=3 m=1 tau=%d slack=%d c=%s delta=%d' % (t, 9 + 1 - 9 * t, c, 3 - 1))
tot = 0
for name, A in blocks.BLOCKS.items():
    E = [frozenset(e) for e in blocks.aps(A)]
    deg = {}
    for e in E:
        for v in e: deg[v] = deg.get(v, 0) + 1
    for g in E:
        if all(deg[x] == 2 for x in g):
            tot += 1
            others = [[f for f in E if x in f and f != g][0] for x in g]
            common = set.intersection(*[set(f) for f in others]) - set(g)
            D = [h for h in E if all(deg[x] == 2 for x in h)]
            rest = [sorted(h) for h in D if h != g and not (h & g) and not (h & common)]
            print('block %s edge %s: pencil point %s of degree %s; other all-degree-2 edges avoiding g and the pencil point: %s'
                  % (name, sorted(g), sorted(common), [deg[v] for v in common], rest))
print('all-degree-2 edges in blocks:', tot)
