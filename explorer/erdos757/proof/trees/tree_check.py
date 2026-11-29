"""Erdős #757, third-route seat: left/right trees of a (4,5)-set and how close their matching numbers are to tau.

For a (4,5)-set A (sorted, indices 0..n-1) every progression has a unique middle j and ends l(j) < j < r(j).
G_L = graph with edges {l(j), j}, G_R = graph with edges {j, r(j)}. Each is a forest (orient l(j) -> j: in-degree <= 1,
arcs increase). A vertex cover of G_L or G_R meets every progression, so tau <= nu(G_L) and tau <= nu(G_R)
(nu = matching number = vertex cover number for forests, by Konig).

Usage:
  python3 tree_check.py selftest            # the ten 14-point blocks and the reader 5/9 family K = 0..5
  python3 tree_check.py jsonl FILE [STEP]   # rows with a "set" (and optional "edges_list") key, gzip allowed
  python3 tree_check.py summary FILE STEP   # saturated / m = n-3 rows: which upper bounds exceed (3n+m)/9
"""
import sys, json, gzip, os, itertools
from fractions import Fraction
import networkx as nx
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'slack'))
VERSION = "tree_check 1.0"


def edges_of(A):
    A = sorted(A); idx = {a: i for i, a in enumerate(A)}
    return len(A), [(i, idx[(a + c) // 2], idx[c]) for i, a in enumerate(A) for c in A[i + 1:]
                    if (a + c) % 2 == 0 and (a + c) // 2 in idx]


def tau(E):
    if not E: return 0
    V = sorted({v for e in E for v in e}); ix = {v: i + 1 for i, v in enumerate(V)}
    def ok(k):
        s = Cadical153()
        for e in E: s.add_clause([ix[v] for v in e])
        if k < len(V):
            s.append_formula(CardEnc.atmost(list(ix.values()), bound=k, top_id=len(V), encoding=EncType.seqcounter).clauses)
        r = s.solve(); s.delete(); return r
    lo, hi = 0, len(V)
    while lo < hi:
        mid = (lo + hi) // 2
        if ok(mid): hi = mid
        else: lo = mid + 1
    return lo


def nu(pairs):
    G = nx.Graph(); G.add_edges_from(pairs)
    assert nx.is_forest(G)
    return len(nx.max_weight_matching(G, maxcardinality=True))


def row(n, E):
    t = tau(E); m = len(E)
    nl = nu([(a, b) for a, b, c in E]); nr = nu([(b, c) for a, b, c in E])
    return dict(n=n, m=m, tau=t, slackA=3 * n + m - 9 * t, nuL=nl, nuR=nr,
                tree_slack=3 * n + m - 9 * min(nl, nr))


def vc(n, pairs):
    """Exact vertex cover number of a graph (SAT)."""
    return tau([tuple(p) for p in pairs])


def other_bounds(n, E):
    """Upper bounds on tau from fixed selection rules (each middle chooses one of its two end pairs)."""
    out = {}
    out['cut'] = min(nu([(a, b) for a, b, c in E if b <= k] + [(b, c) for a, b, c in E if b > k]) for k in range(n))
    d = [0] * n
    for e in E:
        for v in e: d[v] += 1
    out['maxdeg'] = vc(n, [(a, b) if d[a] >= d[c] else (b, c) for a, b, c in E])
    out['maxdegR'] = vc(n, [(a, b) if d[a] > d[c] else (b, c) for a, b, c in E])
    mid = {b: (a, b, c) for a, b, c in E}
    def scan(order, pick):
        T = set()
        for j in order:
            if j in mid and not (set(mid[j]) & T): T.add(pick(mid[j]))
        return len(T)
    out['scanRL'] = scan(range(n - 1, -1, -1), lambda e: e[0])
    out['scanLR'] = scan(range(n), lambda e: e[2])
    return out


def summary(path, step):
    """Saturated and m = n - 3 rows only. Counts rows where each bound B has 9B > 3n + m, and gap B - tau."""
    import collections
    op = gzip.open if path.endswith('.gz') else open
    bad = collections.Counter(); gap = collections.defaultdict(collections.Counter)
    exact = collections.defaultdict(collections.Counter); rows = 0
    for k, line in enumerate(op(path, 'rt')):
        if k % step: continue
        rr = json.loads(line)
        if 'edges_list' in rr: n, E = len(rr['set']), [tuple(e) for e in rr['edges_list']]
        else: n, E = edges_of(rr['set'])
        m = len(E)
        if m < n - 3: continue
        rows += 1; r = row(n, E); t = r['tau']
        b = other_bounds(n, E); b['tree'] = min(r['nuL'], r['nuR'])
        for key, v in b.items():
            gap[key][v - t] += 1
            if 9 * v > 3 * n + m: bad[key] += 1
        exact[min(r['slackA'], 12)][b['tree'] - t] += 1
    print(json.dumps(dict(version=VERSION, file=os.path.basename(path), step=step, rows=rows,
                          rows_bound_exceeds_budget=dict(bad),
                          gap_bound_minus_tau={k: dict(sorted(v.items())) for k, v in gap.items()},
                          tree_gap_by_slackA={s: dict(sorted(v.items())) for s, v in sorted(exact.items())}), indent=1))


def reader_family(K):
    O = [0, 49, 75, 83, 98, 101, 117, 119, 121, 159, 269]
    S = set(Fraction(x) for x in O); cur = list(S)
    for _ in range(K):
        cur = [Fraction(101) + Fraction(18, 269) * x for x in cur]; S |= set(cur)
    sc = 269 ** K
    out = sorted(int(x * sc) for x in S); assert all((x * sc).denominator == 1 for x in S)
    return out


def selftest():
    from blocks import BLOCKS, is45
    ok = True
    for name, A in BLOCKS.items():
        r = row(*edges_of(A)); good = r['tau'] == 6 and r['nuL'] == 6 and r['nuR'] == 6
        ok &= good; print(name, r, flush=True)
    for K in range(6):
        A = reader_family(K); assert len(A) == 11 + 9 * K and is45(A)
        r = row(*edges_of(A)); good = r['tau'] == 4 + 4 * K and r['nuL'] == r['tau']
        ok &= good; print('reader K=%d' % K, r, flush=True)
    print(VERSION, "SELFTEST", "PASS" if ok else "FAIL")


def run_jsonl(path, step):
    op = gzip.open if path.endswith('.gz') else open
    for k, line in enumerate(op(path, 'rt')):
        if k % step: continue
        rr = json.loads(line)
        if 'edges_list' in rr: n, E = len(rr['set']), [tuple(e) for e in rr['edges_list']]
        else: n, E = edges_of(rr['set'])
        out = row(n, E); out['line'] = k; print(json.dumps(out), flush=True)


if __name__ == "__main__":
    if sys.argv[1] == 'selftest': selftest()
    elif sys.argv[1] == 'jsonl': run_jsonl(sys.argv[2], int(sys.argv[3]) if len(sys.argv) > 3 else 1)
    elif sys.argv[1] == 'summary': summary(sys.argv[2], int(sys.argv[3]) if len(sys.argv) > 3 else 1)
