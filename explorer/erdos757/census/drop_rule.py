"""Drop-one-rule census (unordered): smallest 3-graphs violating Conjecture A (9 tau > 3n + m) in a class built from
the rules  L = linear, F = F7-free, S = sparse (e(S) <= |S| - 2 for all |S| >= 2), Q = no copy of Q8 (8 points,
6 edges: (0,3,5) (0,4,6) (1,4,5) (1,6,7) (2,3,6) (2,5,7), not realisable as a (4,5)-set in any order).
SAT (CaDiCaL) over edge variables on n labelled vertices, with tau, F7, Q8 and sparsity as lazy cuts; every vertex is
required to lie in an edge. Usage: python3 drop_rule.py RULES NMAX   e.g. "LFQ" (sparsity dropped), "LSQ" (F7 allowed)."""
import itertools, sys
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from census import max_indep, find_f7

Q8 = [(0, 3, 5), (0, 4, 6), (1, 4, 5), (1, 6, 7), (2, 3, 6), (2, 5, 7)]

def find_copy(edges, pat, pn):
    """a copy (not necessarily induced) of pattern pat (on 0..pn-1) inside edges; returns the image edges or None."""
    E = set(frozenset(e) for e in edges); V = sorted({v for e in edges for v in e})
    adj = {}
    for e in edges:
        for v in e: adj.setdefault(v, []).append(e)
    order = []
    for e in pat:
        for v in e:
            if v not in order: order.append(v)
    def rec(i, g):
        if i == len(order):
            return [tuple(sorted(g[v] for v in e)) for e in pat]
        v = order[i]
        for w in V:
            if w in g.values(): continue
            g[v] = w
            if all(frozenset(g[x] for x in e) in E for e in pat if all(x in g for x in e)):
                r = rec(i + 1, g)
                if r: return r
            del g[v]
        return None
    return rec(0, {})

def sparse_violation(n, edges):
    for k in range(2, n + 1):
        for S in itertools.combinations(range(n), k):
            s = set(S); F = [e for e in edges if set(e) <= s]
            if len(F) > k - 2: return F
    return None

def search(n, m, t, rules):
    pool = IDPool(); E = {e: pool.id(e) for e in itertools.combinations(range(n), 3)}
    s = Cadical153()
    if "L" in rules:
        for u, v in itertools.combinations(range(n), 2):
            L = [E[tuple(sorted((u, v, w)))] for w in range(n) if w not in (u, v)]
            s.append_formula(CardEnc.atmost(L, 1, vpool=pool, encoding=EncType.seqcounter).clauses)
    for v in range(n): s.add_clause([E[e] for e in E if v in e])
    s.append_formula(CardEnc.equals(list(E.values()), m, vpool=pool, encoding=EncType.seqcounter).clauses)
    # symmetry: vertex 0..: weak break, degree of 0 maximal is not imposed (kept simple)
    k = n - t + 1
    while True:
        if not s.solve(): return None
        mod = set(v for v in s.get_model() if v > 0)
        ed = [e for e, v in E.items() if v in mod]
        I = max_indep(n, ed); Iv = [v for v in range(n) if I >> v & 1]
        if len(Iv) >= k:
            for S in list(itertools.combinations(Iv, k))[:8]: s.add_clause([E[e] for e in itertools.combinations(S, 3)])
            continue
        if "F" in rules:
            f = find_f7(ed)
            if f: s.add_clause([-E[tuple(sorted(e))] for e in f]); continue
        if "Q" in rules:
            q = find_copy(ed, Q8, 8)
            if q: s.add_clause([-E[e] for e in q]); continue
        if "S" in rules:
            F = sparse_violation(n, ed)
            if F: s.add_clause([-E[e] for e in F]); continue
        return ed

if __name__ == "__main__":
    rules, nmax = sys.argv[1], int(sys.argv[2])
    for n in range(3, nmax + 1):
        hit = None
        for m in range(1, n * (n - 1) // 6 + 1):
            if "S" in rules and m > n - 2: break
            t = (3 * n + m) // 9 + 1
            if t > n: continue
            r = search(n, m, t, rules)
            print(f"n={n} m={m} tau>={t}: {'FOUND ' + str(r) if r else 'none'}", flush=True)
            if r and not hit: hit = r
        if hit: print("SMALLEST n =", n); break
