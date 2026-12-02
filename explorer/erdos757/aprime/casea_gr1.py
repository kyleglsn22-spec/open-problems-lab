"""CASEA.md section 3.6 data: for random maximal sets I of pairwise non-adjacent degree-3 points that are bad
(val <= k), report the Gallai-Edmonds shape of the leftover graph G, whether Lemma GCOUNT's inequality
3*delta <= 7h - n + 3 holds, whether every D-component is sparse (cyc <= (|K|-1)/2), whether some hub satisfies the
generalised R1 condition (proved sufficient: removing it raises val by 2), and whether a removal / a swap improves.
usage: python3 casea_gr1.py FILE n samples seed"""
import sys, os, ast, random, collections, itertools
import networkx as nx
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from casea_window import setup, val, gallai_edmonds, igraph

def gen_r1(E, R, x, comps, A, L):
    # x's three edges adjacent to three distinct D-components, with A matchable into the remaining components
    cid = {i: j for j, c in enumerate(comps) for i in c}
    adjc = [set(cid[i] for i, f in enumerate(R) if i in cid and set(e) & set(f)) for e in E if x in e]
    for trip in itertools.product(*adjc):
        if len(set(trip)) < 3: continue
        B = nx.Graph(); top = [('a', a) for a in A]; B.add_nodes_from(top)
        for a in A:
            for b in L[a]:
                if b in cid and cid[b] not in trip: B.add_edge(('a', a), ('c', cid[b]))
        if len(nx.bipartite.maximum_matching(B, top_nodes=top)) // 2 == len(A): return True
    return False

def main():
    fn, n, samples, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]); k = (n - 2) // 9
    rng = random.Random(seed); st = collections.Counter(); seen = set()
    for line in open(fn):
        if not line.startswith('(('): continue
        E = ast.literal_eval(line.strip()); deg, adj, D3 = setup(n, E)
        for _ in range(samples):
            I = set(); order = D3[:]; rng.shuffle(order)
            for v in order:
                if not adj[v] & I: I.add(v)
            key = (tuple(E), frozenset(I))
            if key in seen: continue
            seen.add(key); h = len(I); v = val(E, I)
            R = [e for e in E if not set(e) & I]; D, A, comps = gallai_edmonds(R); L = igraph(R)
            delta = h - v; assert delta == len(comps) - len(A)
            cyc = [2 * len(c) + 1 - len(set(p for i in c for p in R[i])) for c in comps]
            sparse = all(2 * y <= len(c) - 1 for y, c in zip(cyc, comps))
            gc = 3 * delta <= 7 * h - n + 3
            if sparse: assert gc                      # Lemma GCOUNT
            st[('all', 'sparse', sparse, 'GCOUNT ineq', gc)] += 1
            if v > k: continue
            g = any(gen_r1(E, R, x, comps, A, L) for x in I)
            rem = any(val(E, I - {x}) > v for x in I)
            sw = any(val(E, (I - {x}) | {y}) > v for x in I for y in D3 if y not in I and adj[y] & I == {x})
            st[('bad', 'sparse', sparse, 'gen-R1 hub', g, 'removal improves', rem, 'swap improves', sw)] += 1
    print('n', n, 'k', k, 'file', fn.split('/')[-1], 'samples', samples, 'seed', seed)
    for key, c in sorted(st.items(), key=lambda x: (x[0][0], -x[1])): print(c, key)

if __name__ == '__main__': main()
