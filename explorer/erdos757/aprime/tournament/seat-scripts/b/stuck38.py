"""Build near-cubic circuits on 9k+2 points (k even) carrying the 'saturated' profile h = 2.5k:
hubs X (2.5k), s = 1.5k+1 loners (points Lam), 2k-1 points O with all three edges hub edges; R = loners only.
Hub types A = (LL, LL, OO), B = (LL, LO, OO).  R1 fails at every hub, I = X is maximal, val = k-1 (bad)."""
import random, sys, itertools, collections
sys.path.insert(0, '.')
from lib import *

def build(k, rng):
    h = 5*k//2; s = 3*k//2 + 1; nO = 2*k - 1; n = 9*k + 2
    X = list(range(h)); Lam = list(range(h, h+3*s)); O = list(range(h+3*s, n))
    loner = {p: (p-h)//3 for p in Lam}
    doors = [h+3*j for j in rng.sample(range(s), 3)]            # 3 doors on distinct loners
    # types: 4a+3b = 6s-3, 2a+3b = 3nO  -> a = (6s-3-3nO)/2
    a = (6*s - 3 - 3*nO)//2; b = h - a
    assert 4*a+3*b == 6*s-3 and 2*a+3*b == 3*nO, (a, b)
    # O slots: each O point 3; OO edges h (one per hub) use 2h slots; LO edges b use b slots
    slotsO = [o for o in O for _ in range(3)]; rng.shuffle(slotsO)
    lo_O = slotsO[:b]; rest = slotsO[b:]
    OO = [tuple(rest[2*i:2*i+2]) for i in range(h)]
    if any(x == y for x, y in OO) or len(set(frozenset(p) for p in OO)) < h: return None
    slotsL = [p for p in Lam for _ in range(1 if p in doors else 2)]; rng.shuffle(slotsL)
    lo_L = slotsL[:b]; rest = slotsL[b:]
    LL = [tuple(rest[2*i:2*i+2]) for i in range(2*a+b)]
    if any(loner[x] == loner[y] for x, y in LL) or len(set(frozenset(p) for p in LL)) < len(LL): return None
    E = [tuple(Lam[3*j:3*j+3]) for j in range(s)]
    for i, x in enumerate(X):
        E.append((x,)+OO[i])
        if i < a: E.append((x,)+LL[2*i]); E.append((x,)+LL[2*i+1])
        else:
            j = i - a; E.append((x,)+LL[2*a+j]); E.append((x, lo_L[j], lo_O[j]))
    if any(len(set(e)) < 3 for e in E): return None
    E = [tuple(sorted(e)) for e in E]
    if not linear(E): return None
    return n, E, X

if __name__ == '__main__':
    k = int(sys.argv[1]); seed = int(sys.argv[2]); want = int(sys.argv[3])
    rng = random.Random(seed); got = 0; tries = 0; stats = collections.Counter()
    while got < want and tries < 2000000:
        tries += 1
        r = build(k, rng)
        if r is None: stats['nonlinear'] += 1; continue
        n, E, X = r
        if not pebble_circuit(n, list(E)): stats['notcircuit'] += 1; continue
        if has_f7_q8(n, list(E)): stats['f7q8'] += 1; continue
        got += 1
        t, T = tau(n, E, ub=4*k+2)
        v = val(E, X)
        m11 = improving(n, E, X, 1, 1)
        m20 = improving(n, E, X, 2, 0)
        print('CIRCUIT', tuple(E)); print('  n', n, 'tau', t, '4k', 4*k, 'val(X)', v, 'k+1', k+1, 'LOC(1,1) improving move:', m11, ' (2,0) move:', m20, flush=True)
    print('tries', tries, dict(stats))
