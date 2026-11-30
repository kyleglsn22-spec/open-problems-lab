"""On-call 22 item 5: can the three doors of a (K1) circuit form an edge?

If g = d1 d2 d3 is an edge of the circuit Z (c edges on c + 1 points, doors of degree 2, other points degree 3), then
Y = Z - g has n - 2 edges, so it is connected (components each have e <= n_i - 2), and has exactly three degree-1
points (the doors) and all others of degree 3. For c + 1 >= 9, (K1) forces Y to be F7- and Q8-free, so Y is one of
the enumerated connected classes. For each such Y with the three leaves pairwise non-adjacent: is Z = Y + g a
circuit (every proper edge subset sparse) and does Z - v lie in Q for every v (K1)?
usage: python3 conjb_dooredge.py classes.pkl
"""
import collections, itertools, os, pickle, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from aprime_core import H, has_f7, has_q8


def sparse_all(n, E):
    """every non-empty edge subset spans >= |F| + 2 points (sub-collections of size < len(E))."""
    for S in range(1, 1 << n):
        pts = bin(S).count('1'); e = sum(1 for f in E if all((S >> v) & 1 for v in f))
        if e and e > pts - 2: return False
    return True


def inQ(n, E):
    h = H(n)
    for e in E:
        if not (h.linear_ok(e) and h.sparse_ok(e)): return False
        h.add(e)
    return not has_f7(h) and not has_q8(h)


cl = pickle.load(open(sys.argv[1], 'rb')); st = collections.Counter(); ex = []
for n, E in cl:
    if len(E) != n - 2: continue
    deg = collections.Counter(v for e in E for v in e)
    ones = [v for v in range(n) if deg[v] == 1]
    if len(ones) != 3 or any(deg[v] not in (1, 3) for v in range(n)): continue
    st['Y candidates'] += 1
    adj = {frozenset(p) for e in E for p in itertools.combinations(e, 2)}
    if any(frozenset(p) in adj for p in itertools.combinations(ones, 2)): st['leaves adjacent'] += 1; continue
    Z = list(E) + [tuple(ones)]
    # circuit: Z itself violates sparsity, every proper sub-collection is sparse
    minimal = all(sparse_all(n, [f for f in Z if f != g]) for g in Z)
    if not minimal: st['not a circuit'] += 1; continue
    st['circuits with door edge'] += 1
    k1 = all(inQ(n - 1, [tuple(sorted(x - (x > v) for x in f)) for f in Z if v not in f]) for v in range(n))
    st['... and (K1) holds'] += k1
    if k1 and len(ex) < 5: ex.append((n, Z))
print(dict(st))
for x in ex: print("example", x)
