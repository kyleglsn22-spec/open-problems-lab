"""Idea-seat on-call 37, checks T1-T2: connected MIX-tight mixed hypergraphs from H/I, H a connected Q8-free member
of C up to NMAX points and I independent (all I).  For every (H, I) with MIX-slack 0, take M = H/I, delete the
vertices carrying a 1-edge (with their edges), split into connected components, and keep the components of MIX-slack
0 (MIX holds on all of them here, and slack adds over components).  Up to isomorphism (incidence graph, VF2):
counts by (n, m3, m2), and which are PRIME (no cut vertex, and no 2-edge whose removal disconnects).
usage: python3 joba_t1.py CLASSES_PKL NMAX
CLASSES_PKL is the list written by `python3 make_classes_pkl.py 12 classes_12.pkl` (all connected Q8-free members
of C up to 12 points, 118,969 classes; not in git, about 55 minutes). The committed log used NMAX = 11."""
import collections, itertools, pickle, os, sys
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from aprime_core import alpha
from joba_mix import mix_all
WT = {3: 1, 2: 3, 1: 6}


def mslack(V, E):
    idx = {v: i for i, v in enumerate(V)}; Es = [tuple(idx[v] for v in e) for e in E]
    return 3 * len(V) + sum(WT[len(e)] for e in E) - 9 * (len(V) - alpha(len(V), Es))


def comps(V, E):
    par = {v: v for v in V}
    def f(x):
        while par[x] != x: x = par[x]
        return x
    for e in E:
        for u in e[1:]: par[f(u)] = f(e[0])
    out = collections.defaultdict(lambda: ([], []))
    for v in V: out[f(v)][0].append(v)
    for e in E: out[f(e[0])][1].append(e)
    return list(out.values())


def inc_graph(V, E):
    g = nx.Graph()
    for v in V: g.add_node(('v', v), c=0)
    for i, e in enumerate(E):
        g.add_node(('e', i), c=len(e))
        for v in e: g.add_edge(('v', v), ('e', i))
    return g


def connected(V, E): return len(comps(V, E)) == 1


def prime(V, E):
    if len(V) <= 2: return True
    for v in V:
        V2 = [u for u in V if u != v]; E2 = [tuple(u for u in e if u != v) for e in E]
        E2 = [e for e in E2 if e]
        if not connected(V2, E2): return False
    for i, e in enumerate(E):
        if len(e) == 2 and not connected(V, E[:i] + E[i + 1:]): return False
    return True


def main():
    NMAX = int(sys.argv[2]); reps = collections.defaultdict(list); found = collections.Counter()
    for n, E in pickle.load(open(sys.argv[1], 'rb')):
        if n > NMAX: continue
        E = list(E); I, pI, m, tauI, ms = mix_all(n, E)
        for j in [int(x) for x in (ms == 0).nonzero()[0]]:
            Iset = {v for v in range(n) if (int(I[j]) >> v) & 1}
            V = [v for v in range(n) if v not in Iset]; M = [tuple(v for v in e if v not in Iset) for e in E]
            ones = {e[0] for e in M if len(e) == 1}
            V = [v for v in V if v not in ones]; M = [e for e in M if not set(e) & ones]
            for Vc, Ec in comps(V, M):
                if not Ec or mslack(Vc, Ec) != 0: continue
                cnt = collections.Counter(len(e) for e in Ec)
                key = (len(Vc), cnt[3], cnt[2])
                g = inc_graph(Vc, Ec)
                nm = lambda a, b: a['c'] == b['c']
                if any(GraphMatcher(g, h, node_match=nm).is_isomorphic() for h, _ in reps[key]): continue
                reps[key].append((g, (sorted(Vc), sorted(Ec))))
    tot = 0; primes = []
    print("connected MIX-tight mixed graphs up to isomorphism, (n, m3, m2) -> count (primes):")
    for key in sorted(reps):
        pr = [r for g, r in reps[key] if prime(*r)]
        primes += [(key, r) for r in pr]; tot += len(reps[key])
        print("   ", key, len(reps[key]), f"({len(pr)} prime)")
    print("total", tot, "primes", len(primes))
    print("primes:"); [print("   ", k, r[1]) for k, r in primes[:80]]


if __name__ == '__main__':
    main()
