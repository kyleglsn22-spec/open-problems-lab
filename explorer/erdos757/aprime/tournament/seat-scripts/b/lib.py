"""Scratch helpers (no networkx/pysat/ortools available): circuit tests copied from the repo, own tau and matching."""
import itertools, collections, re, sys
SRC = open((__import__('os').path.dirname(__import__('os').path.abspath(__file__))+'/../../../../aprime/conjb_caseA_anneal.py')).read()
SRC = SRC.replace('from ortools.sat.python import cp_model', '')
SRC = SRC.split('def tau_count')[0]
exec(SRC)   # pebble_circuit, linear, has_f7_q8

def tau(n, E, ub=None):
    E = [tuple(e) for e in E]
    inc = collections.defaultdict(list)
    for i, e in enumerate(E):
        for v in e: inc[v].append(i)
    best = [ub if ub is not None else n]; bestT = [None]
    def lb(unc):
        used = set(); c = 0
        for i in unc:
            e = E[i]
            if not (used & set(e)): used |= set(e); c += 1
        return c
    def rec(unc, T):
        if not unc:
            if len(T) < best[0] or bestT[0] is None: best[0] = len(T); bestT[0] = list(T)
            return
        if len(T) + lb(unc) >= best[0] and bestT[0] is not None: return
        if len(T) + lb(unc) > best[0]: return
        # choose edge whose points cover fewest uncovered (most constrained): pick point with max cover first
        cnt = collections.Counter(v for i in unc for v in E[i])
        e = min((E[i] for i in unc), key=lambda e: max(cnt[v] for v in e))
        for v in sorted(e, key=lambda v: -cnt[v]):
            rec([i for i in unc if v not in E[i]], T + [v])
    rec(list(range(len(E))), [])
    return best[0], bestT[0]

def max_matching(nv, adj):
    """Edmonds blossom, adj: list of lists. returns size."""
    match = [-1]*nv; p = [0]*nv; base = [0]*nv
    def lca(a, b, used_base):
        seen = [False]*nv
        while True:
            a = base[a]; seen[a] = True
            if match[a] == -1: break
            a = p[match[a]]
        while True:
            b = base[b]
            if seen[b]: return b
            b = p[match[b]]
    def mark(v, b, x, blossom):
        while base[v] != b:
            blossom[base[v]] = blossom[base[match[v]]] = True
            p[v] = x; x = match[v]; v = p[match[v]]
    def find(root):
        used = [False]*nv
        for i in range(nv): p[i] = -1; base[i] = i
        used[root] = True; q = [root]; qi = 0
        while qi < len(q):
            v = q[qi]; qi += 1
            for to in adj[v]:
                if base[v] == base[to] or match[v] == to: continue
                if to == root or (match[to] != -1 and p[match[to]] != -1):
                    cb = lca(v, to, None); blossom = [False]*nv
                    mark(v, cb, to, blossom); mark(to, cb, v, blossom)
                    for i in range(nv):
                        if blossom[base[i]]:
                            base[i] = cb
                            if not used[i]: used[i] = True; q.append(i)
                elif p[to] == -1:
                    p[to] = v
                    if match[to] == -1: return to
                    used[match[to]] = True; q.append(match[to])
        return -1
    for v in range(nv):
        if match[v] == -1:
            u = find(v)
            while u != -1:
                pv = p[u]; ppv = match[pv]; match[u] = pv; match[pv] = u; u = ppv
    return sum(1 for x in match if x != -1)//2

def val(E, I):
    I = set(I)
    R = [e for e in E if not (set(e) & I)]
    byp = collections.defaultdict(list)
    for i, e in enumerate(R):
        for v in e: byp[v].append(i)
    adj = [set() for _ in R]
    for v, l in byp.items():
        for a, b in itertools.combinations(l, 2): adj[a].add(b); adj[b].add(a)
    nu = max_matching(len(R), [list(s) for s in adj])
    return len(I) - (len(R) - 2*nu)

def setup(n, E):
    deg = collections.Counter(v for e in E for v in e)
    adj = collections.defaultdict(set)
    for e in E:
        for a, b in itertools.permutations(e, 2): adj[a].add(b)
    D3 = [v for v in range(n) if deg[v] == 3]
    return deg, adj, D3

def improving(n, E, I, r, a):
    """first (r,a) move improving (val,|I|) lexicographically, or None"""
    deg, adj, D3 = setup(n, E); I = frozenset(I); v0 = (val(E, I), len(I))
    for rr in range(r+1):
        for out in itertools.combinations(sorted(I), rr):
            J = I - set(out)
            cand = [y for y in D3 if y not in J and not (adj[y] & J)]
            for aa in range(a+1):
                for inn in itertools.combinations(cand, aa):
                    if any(q in adj[p] for p, q in itertools.combinations(inn, 2)): continue
                    K = J | set(inn)
                    if K != I and (val(E, K), len(K)) > v0: return (out, inn, val(E, K))
    return None
