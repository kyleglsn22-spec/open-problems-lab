"""Build Wilhelm's lattice P_{p,m} for a marking with |m(l)| = w and C(w,2) >= p-1, and check by brute force
(small p) that it is a lattice, that mu(b_l) = 0, and that every element is a meet of level-1 elements.
usage: python3 lattice.py p [seed]"""
import sys, random, itertools
from medsat import lines, wmin, random_marking

def build(p, mark):
    L = lines(p)
    els = ['top'] + [('a', q) for q in itertools.product(range(p), repeat=2)]
    up = {'top': set()}
    for q in itertools.product(range(p), repeat=2):
        up[('a', q)] = {'top'}
    for i, (l, m) in enumerate(zip(L, mark)):
        ms = sorted(m)
        pairs = list(itertools.combinations(ms, 2))
        # p-1 distinct pairs covering m: greedy cover first, then fill
        chosen, cov = [], set()
        for pr in pairs:
            if not (set(pr) <= cov):
                chosen.append(pr); cov |= set(pr)
        for pr in pairs:
            if len(chosen) >= p - 1: break
            if pr not in chosen: chosen.append(pr)
        assert len(chosen) == p - 1 and cov == set(ms)
        b = ('b', i)
        up[b] = {'top'} | {('a', q) for q in l}
        for z, pr in enumerate(chosen):
            c = ('c', i, z)
            up[c] = {'top', ('a', pr[0]), ('a', pr[1])}
            up[b].add(c)
    up['bot'] = set(up) - set()
    up['bot'] = {e for e in up if e != 'bot'}
    for e in up: up[e] = set(up[e])
    return up

def check(p, mark):
    up = build(p, mark)
    E = list(up)
    ge = {e: up[e] | {e} for e in E}            # elements >= e
    down = {e: {f for f in E if e in ge[f]} for e in E}   # elements <= e
    # meets
    for x, y in itertools.combinations(E, 2):
        lb = down[x] & down[y]
        g = [z for z in lb if lb <= down[z]]
        assert len(g) == 1, (x, y)
    # mobius
    order = sorted(E, key=lambda e: len(up[e]))
    mu = {}
    for e in order:
        mu[e] = 1 if e == 'top' else -sum(mu[u] for u in up[e])
    assert all(mu[e] == 0 for e in E if e != 'bot' and e[0] == 'b')
    assert all(mu[e] == 1 for e in E if e[0] == 'c')
    atoms = [e for e in E if e[0] == 'a']
    for e in E:
        if e == 'top': continue
        A = [a for a in atoms if a in ge[e]]
        lb = set.intersection(*(down[a] for a in A))
        assert max(lb, key=lambda z: len(down[z])) == e and lb <= down[e]
    print(f"p={p}: {len(E)} elements = p^3+2p^2+2 = {p**3+2*p*p+2}; lattice, mu(b)=0, meet-of-atoms all OK; mu(bot)={mu['bot']}")

if __name__ == '__main__':
    p = int(sys.argv[1]); seed = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    check(p, random_marking(p, wmin(p), random.Random(seed)))
