"""Job (a), idea-seat on-call 28 Q5/Q6.

Q5: the unblocked D2 moves on the nine blocks: which slack-1 classes do they land on (distinct up to isomorphism,
    leafless?, n, m)?
Q6: is every degree-2 point of the blocks and leafless slack-1 classes in a T7 as v or a? T7 = edges vab, vcd, acy,
    bcz (pencil at c: cvd, cay, cbz, plus vab), with d(v) = d(a) = 2.
usage: python3 joba_q56.py
"""
import collections, itertools, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import networkx as nx
from networkx.algorithms import isomorphism as iso
from aprime_core import H, has_q8, has_f7, alpha
from joba_d2 import classes, sparse_ok


def inc_graph(n, E):
    G = nx.Graph(); G.add_nodes_from(range(n), t=0)
    for i, e in enumerate(E):
        G.add_node(('e', i), t=1)
        for v in e: G.add_edge(v, ('e', i))
    return G


def in_T7(E, d, p):
    for e in E:
        if p not in e: continue
        for v, a in itertools.permutations(e, 2):
            if p not in (v, a) or d[v] != 2 or d[a] != 2: continue
            b = [x for x in e if x not in (v, a)][0]
            ev = [f for f in E if v in f and f != e][0]; ea = [f for f in E if a in f and f != e][0]
            sh = (set(ev) & set(ea)) - {v, a}
            if not sh: continue
            c = sh.pop()
            if any(b in f and c in f for f in E): return True
    return False


blocks = list(classes(0)); parents = []
for n, E in blocks:
    d = collections.Counter(v for e in E for v in e)
    for e in E:
        for v, a in itertools.permutations(e, 2):
            if v > a or d[v] != 2 or d[a] != 2: continue
            ev = [f for f in E if v in f and f != e][0]; ea = [f for f in E if a in f and f != e][0]
            cd = [x for x in ev if x != v]; xy = [x for x in ea if x != a]
            for g in itertools.combinations(sorted(set(cd) | set(xy)), 3):
                if not (set(g) & set(cd) and set(g) & set(xy)): continue
                keep = [x for x in range(n) if x not in (v, a)]; idx = {x: i for i, x in enumerate(keep)}
                E2 = [tuple(sorted(idx[x] for x in f)) for f in E if v not in f and a not in f]
                g2 = tuple(sorted(idx[x] for x in g))
                if any(len(set(g2) & set(f)) >= 2 for f in E2): continue
                E3 = E2 + [g2]; hh = H(n - 2)
                for f in E3: hh.add(f)
                if sparse_ok(n - 2, E3) and not has_f7(hh) and not has_q8(hh): parents.append((n - 2, E3))
distinct = []
for n, E in parents:
    G = inc_graph(n, E)
    if not any(nn == n and iso.GraphMatcher(G, H2, node_match=lambda x, y: x['t'] == y['t']).is_isomorphic() for nn, _, H2 in distinct):
        distinct.append((n, E, G))
print(f"Q5: {len(parents)} unblocked block moves land on {len(distinct)} distinct classes:")
for n, E, _ in distinct:
    d = collections.Counter(v for e in E for v in e)
    print("   n, m, slack, leafless:", n, len(E), 3 * n + len(E) - 9 * (n - alpha(n, E)), min(d[v] for v in range(n)) >= 2, E)
for label, cls in (('blocks', blocks), ('leafless slack-1', list(classes(1)))):
    tot = inn = 0; cl_all = 0
    for n, E in cls:
        d = collections.Counter(v for e in E for v in e); pts = [p for p in range(n) if d[p] == 2]
        r = [in_T7(E, d, p) for p in pts]; tot += len(r); inn += sum(r); cl_all += all(r)
    print(f"Q6 {label}: {inn} of {tot} degree-2 points lie in a T7 as v or a; classes where all do: {cl_all} of {len(cls)}")
