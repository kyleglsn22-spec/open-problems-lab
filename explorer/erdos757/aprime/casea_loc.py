"""Notes 757-HC1 (CASEA.md): the local-search form LOC of case (A).

Star account (STARS.md) for a near-cubic circuit Z: for a set I of pairwise non-adjacent degree-3 points let
R = edges of Z avoiding I and delta(I) = |R| - 2*nu, nu = maximum matching of the intersection graph of R. Then
T(I) = I + one point per matched pair + one point per unmatched edge is a transversal of size (m - |I| + delta(I))/2,
and tau(Z) = min over I of that (STARS.md). So tau(Z) <= 4k  <=>  some I has
val(I) = |I| - delta(I) >= k + 1.

LOC(r,a): every I that is a local optimum of the pair (val(I), |I|) (lexicographic) under "remove at most r points of
I, then add at most a points, keeping I pairwise non-adjacent" has val(I) >= k + 1.

This script checks LOC(r,a) EXHAUSTIVELY on given circuits: it lists every independent set I of degree-3 points,
computes val(I), and tests local optimality against the whole (r,a) neighbourhood.
usage: python3 casea_loc.py FILE n r a        (FILE: one circuit per line, Python tuple of 3-tuples)
       python3 casea_loc.py --selftest
"""
import sys, ast, collections, itertools
import networkx as nx


def setup(n, E):
    deg = collections.Counter(v for e in E for v in e)
    adj = collections.defaultdict(set)
    for e in E:
        for a, b in itertools.permutations(e, 2): adj[a].add(b)
    D3 = [v for v in range(n) if deg[v] == 3]
    return deg, adj, D3


def val(E, I):
    R = [e for e in E if not (set(e) & I)]
    L = nx.Graph(); L.add_nodes_from(range(len(R))); byp = collections.defaultdict(list)
    for i, e in enumerate(R):
        for v in e: byp[v].append(i)
    for v, l in byp.items():
        for a, b in itertools.combinations(l, 2): L.add_edge(a, b)
    d = len(R) - 2 * len(nx.max_weight_matching(L, maxcardinality=True))
    return len(I) - d


def indep_sets(D3, adj):
    out = []
    def rec(i, cur):
        if i == len(D3): out.append(frozenset(cur)); return
        rec(i + 1, cur)
        v = D3[i]
        if not (adj[v] & cur): cur.add(v); rec(i + 1, cur); cur.discard(v)
    rec(0, set()); return out


def check(n, E, r, a):
    """returns (bad local optima [(I, val)], number of local optima, best val - (k+1))"""
    k = (n - 2) // 9; deg, adj, D3 = setup(n, E)
    S = indep_sets(D3, adj); V = {I: val(E, set(I)) for I in S}; bad = []; nloc = 0
    for I, v in V.items():
        better = False
        for rr in range(r + 1):
            for out in itertools.combinations(sorted(I), rr):
                J = I - set(out)
                cand = [y for y in D3 if y not in J and not (adj[y] & J)]
                for aa in range(a + 1):
                    for inn in itertools.combinations(cand, aa):
                        if any(q in adj[p] for p, q in itertools.combinations(inn, 2)): continue
                        K = J | set(inn)
                        if K != I and (V[K], len(K)) > (v, len(I)): better = True; break
                    if better: break
                if better: break
            if better: break
        if not better:
            nloc += 1
            if v < k + 1: bad.append((sorted(I), v))
    return bad, nloc, max(V.values()) - (k + 1)


def selftest():
    # 11-point circuit where LOC(1,1) and LOC(1,2) fail at I = {3,5} but LOC(2,2) holds (found by random sampling)
    E = ((0, 1, 3), (0, 2, 5), (0, 6, 7), (1, 4, 5), (1, 8, 10), (2, 4, 7), (2, 6, 9), (3, 4, 10), (3, 7, 8), (5, 9, 10))
    b11 = check(11, E, 1, 1)[0]; b22 = check(11, E, 2, 2)[0]
    ok = ([3, 5], 0) in b11 and b22 == []
    print("SELFTEST", "PASS" if ok else "FAIL", b11, b22)
    return ok


if __name__ == "__main__":
    if sys.argv[1] == "--selftest": sys.exit(0 if selftest() else 1)
    fn, n, r, a = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    tot = badc = 0; ex = None; hist = collections.Counter()
    for line in open(fn):
        if not line.startswith("(("): continue
        E = ast.literal_eval(line.strip()); bad, nloc, opt = check(n, E, r, a); tot += 1; hist[opt] += 1
        if bad: badc += 1; ex = ex or (E, bad[:3])
    print("n=%d LOC(%d,%d): circuits %d, with a bad local optimum %d; histogram of (best val - (k+1)): %s"
          % (n, r, a, tot, badc, sorted(hist.items())))
    if ex: print("example", ex)
