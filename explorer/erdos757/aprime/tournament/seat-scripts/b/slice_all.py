"""Near-tight Q8-free classes with max degree 3: is the star-account optimum reached by an I with delta(I) <= 1
(delta = 0 or the parity-forced 1), and what is the least |I| among optimal I compared with the 'target' h?
s = def - m/2 + 4.5*val, val(I) = |I| - delta(I)."""
import sys, gzip, itertools, collections
sys.path.insert(0, '.')
from lib import *
res = collections.Counter(); ex = {}
for line in gzip.open((__import__('os').path.dirname(__import__('os').path.abspath(__file__))+'/../../../../tight/results/near_tight_classes.log.gz'), 'rt'):
    if not line.startswith('CLASS'): continue
    head, rest = line.split(')', 1); n, m, t = eval(head.split('(', 1)[1].join('()'))
    f = rest.split(); q8 = f[2]
    if q8 != '-': continue
    E = [tuple(int(x) for x in w.split('.')) for w in f if w[0].isdigit() and '.' in w]
    assert len(E) == m, (line, E)
    deg, adj, D3 = setup(n, E)
    if max(deg.values()) > 3: res[('skip maxdeg>3', (n, m, t))] += 1; continue
    s = 3*n + m - 9*t; de = 3*n - 3*m; vstar = (2*s - 2*de + m)//9      # optimal val
    assert 9*vstar == 2*s - 2*de + m
    best = None   # least delta among optimal I, and least |I|
    def rec(i, cur):
        global best
        if i == len(D3):
            v = val(E, cur)
            if v == vstar:
                d = len(cur) - v
                if best is None or d < best: best = d
            return
        rec(i+1, cur)
        x = D3[i]
        if not (adj[x] & cur): cur.add(x); rec(i+1, cur); cur.discard(x)
    rec(0, set())
    par = (m - vstar) % 2      # delta = |I| - val, |R| = m-3|I| ; delta ≡ m - 3|I| mod 2 ... least possible delta has parity of (m+|I|)
    key = ((n, m, t), 'least delta among optimal I', best)
    res[key] += 1; ex.setdefault(key, E)
for k_, c in sorted(res.items(), key=str): print(c, k_)
for k_, E in ex.items():
    if k_[2] and k_[2] > 0: print('example', k_, E)
