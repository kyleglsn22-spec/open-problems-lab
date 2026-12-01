"""Structure of the tau = 4k circuits collected by conjb_caseA_anneal.py (dumpfile): isomorphism classes (WL hash +
networkx isomorphism on the incidence graph), tight proper point sets (e[S] = |S| - 2, 5 <= |S| < n) by size, doors.
usage: python3 conjb_caseA_analyze.py dumpfile [n]
"""
import ast, networkx as nx, numpy as np, collections, sys
n = int(sys.argv[2]) if len(sys.argv) > 2 else 20
L = [ast.literal_eval(l) for l in open(sys.argv[1])]
def inc(E):
    G = nx.Graph()
    for v in range(n): G.add_node(('v', v), t=0)
    for i, e in enumerate(E):
        G.add_node(('e', i), t=1)
        for v in e: G.add_edge(('v', v), ('e', i))
    return G
classes = []
for E in L:
    G = inc(E); h = nx.weisfeiler_lehman_graph_hash(G, node_attr='t', iterations=5)
    found = False
    for c in classes:
        if c[0] == h and nx.is_isomorphic(c[1], G, node_match=lambda a, b: a['t'] == b['t']):
            c[3] += 1; found = True; break
    if not found: classes.append([h, G, E, 1])
print("labelled", len(L), "iso classes", len(classes))
masks = np.arange(1 << n, dtype=np.int64); pc = np.zeros(1 << n, dtype=np.int64)
for v in range(n): pc += (masks >> v) & 1
for h, G, E, cnt in classes:
    ein = np.zeros(1 << n, dtype=np.int64)
    for e in E:
        em = sum(1 << v for v in e); ein += ((masks & em) == em)
    tight = (ein == pc - 2) & (pc >= 5) & (pc < n)
    sizes = collections.Counter(pc[tight].tolist())
    doors = [v for v in range(n) if sum(v in e for e in E) == 2]
    # doors pairwise adjacent?
    adj = [any(a in e and b in e for e in E) for a, b in [(doors[0], doors[1]), (doors[0], doors[2]), (doors[1], doors[2])]]
    print(f"x{cnt}: tight proper sets by size {dict(sorted(sizes.items()))}, doors {doors} adjacent pairs {sum(adj)}")
