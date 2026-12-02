# LOC step 3 data for CASEA.md section 3.5: bad maximal I of "all-loner" shape (A empty, every Gallai-Edmonds
# D-component a single isolated R-edge), the removal rule R1, and the averaging window.
# Usage: python3 casea_window.py FILE n samples seed
#   For each circuit in FILE, draws `samples` random maximal independent sets I of degree-3 points and, for the bad
#   ones (val <= k) of all-loner shape, reports h=|I|, s=#loners, the number of hubs where R1 applies, and whether the
#   instance is in the averaging window (6s - doors on loners <= 4h).
import sys, ast, collections, itertools, random
import networkx as nx

def setup(n, E):
    deg = collections.Counter(v for e in E for v in e)
    adj = collections.defaultdict(set)
    for e in E:
        for a, b in itertools.permutations(e, 2): adj[a].add(b)
    return deg, adj, [v for v in range(n) if deg[v] == 3]

def igraph(R):
    L = nx.Graph(); L.add_nodes_from(range(len(R))); byp = collections.defaultdict(list)
    for i, e in enumerate(R):
        for v in e: byp[v].append(i)
    for l in byp.values():
        for a, b in itertools.combinations(l, 2): L.add_edge(a, b)
    return L

def nu(L): return len(nx.max_weight_matching(L, maxcardinality=True))

def val(E, I):
    R = [e for e in E if not set(e) & I]
    return len(I) - (len(R) - 2 * nu(igraph(R)))

def gallai_edmonds(R):
    L = igraph(R); m0 = nu(L); D = set()
    for x in list(L.nodes()):
        L2 = L.copy(); L2.remove_node(x)
        if nu(L2) == m0: D.add(x)
    A = set(y for x in D for y in L[x] if y not in D)
    return D, A, [sorted(c) for c in nx.connected_components(L.subgraph(D))]

def r1(E, x, loners):
    # R1 applies at hub x if its 3 edges have distinct representatives among the loners they meet.
    hx = [e for e in E if x in e]; B = nx.Graph(); top = []
    for i, e in enumerate(hx):
        B.add_node(('e', i)); top.append(('e', i))
        for j, l in enumerate(loners):
            if set(e) & set(l): B.add_edge(('e', i), ('l', j))
    return len(nx.bipartite.maximum_matching(B, top_nodes=top)) // 2 == 3

def main():
    fn, n, samples, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]); k = (n - 2) // 9
    rng = random.Random(seed); st = collections.Counter(); seen = set()
    for line in open(fn):
        if not line.startswith('(('): continue
        E = ast.literal_eval(line.strip()); deg, adj, D3 = setup(n, E)
        doors = {v for v in range(n) if deg[v] == 2}
        for _ in range(samples):
            I = set(); order = D3[:]; rng.shuffle(order)
            for v in order:
                if not adj[v] & I: I.add(v)
            key = (tuple(E), frozenset(I))
            if key in seen: continue
            seen.add(key); st['distinct maximal I'] += 1
            v = val(E, I)
            assert (len(E) - v) % 2 == 0          # PARITY
            if v >= k + 1: continue
            st['bad'] += 1
            R = [e for e in E if not set(e) & I]; D, A, comps = gallai_edmonds(R)
            if A or any(len(c) > 1 for c in comps): st['bad, not all-loner'] += 1; continue
            loners = [R[c[0]] for c in comps]; s = len(loners); lp = set(p for l in loners for p in l)
            assert 3 * s <= 7 * len(I) - n + 3     # COUNT
            good = sum(r1(E, x, loners) for x in I)
            window = 6 * s - len(lp & doors) <= 4 * len(I)
            st[('all-loner', 'h', len(I), 's', s, 'val', v, 'window', window, 'R1 hubs>0', good > 0)] += 1
    print('n', n, 'k', k, 'file', fn.split('/')[-1], 'samples', samples, 'seed', seed)
    for key, c in sorted(st.items(), key=lambda x: (isinstance(x[0], tuple), -x[1])): print(c, key)

if __name__ == '__main__': main()
