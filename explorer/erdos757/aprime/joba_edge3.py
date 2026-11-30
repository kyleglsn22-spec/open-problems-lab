"""Lemma EDGE3 sanity data: for every all-degree-2 edge xyz in the 9 blocks, compute beta_1 (each pair), beta_2,
beta_3 for B = H - {x,y,z} directly, and check tau(H) = tau(B) + 1 + min(beta_2, 1 + beta_1, 2).
usage: python3 joba_edge3.py"""
import collections, itertools, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from joba_cuts import all_classes
from joba_cuts2 import tau
def beta(Bp, E, pairs, j, tB):
    # least extra over tau(B) for a transversal of B meeting >= j of the pairs: min over j-subsets of required pairs
    return min(tau(Bp, E, [tuple(P) for P in S]) for S in itertools.combinations(pairs, j)) - tB
st = collections.Counter()
for n, E, s, q8 in all_classes():
    if s != 0 or q8 or n != 14: continue
    deg = collections.Counter(v for e in E for v in e); tH = tau(range(n), E)
    for e in E:
        if any(deg[v] != 2 for v in e): continue
        pairs = [set([g for g in E if v in g and g != e][0]) - {v} for v in e]
        Bp = [v for v in range(n) if v not in e]; tB = tau(Bp, E)
        b1s = tuple(tau(Bp, E, [tuple(P)]) - tB for P in pairs)
        b1, b2, b3 = min(b1s), beta(Bp, E, pairs, 2, tB), beta(Bp, E, pairs, 3, tB)
        ok = tH == tB + 1 + min(b2, 1 + b1, 2)
        st[('beta1 per pair', b1s, 'beta2', b2, 'beta3', b3, 'formula (1) holds', ok)] += 1
for k, v in st.items(): print("   ", k, v)
