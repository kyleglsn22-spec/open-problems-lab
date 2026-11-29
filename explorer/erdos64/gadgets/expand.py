"""Build the actual graph for a gsearch SOL line and print it as graph6 (for independent checking).
usage: python3 expand.py LIB 'SOL ... base=<g6> assign=g:perm,...'"""
import sys
PERMS = [(0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)]
def g6dec(s):
    n = ord(s[0]) - 63; bits = []
    for ch in s[1:]:
        d = ord(ch) - 63; bits += [(d >> k) & 1 for k in range(5, -1, -1)]
    adj = [[] for _ in range(n)]; p = 0
    for j in range(1, n):
        for i in range(j):
            if bits[p]: adj[i].append(j); adj[j].append(i)
            p += 1
    return n, [sorted(a) for a in adj]
def g6enc(n, edges):
    m = [[0]*n for _ in range(n)]
    for a, b in edges: m[a][b] = m[b][a] = 1
    bits = [m[i][j] for j in range(1, n) for i in range(j)]
    bits += [0] * (-len(bits) % 6)
    hdr = chr(n + 63) if n < 63 else '~' + ''.join(chr(63 + ((n >> s) & 63)) for s in (12, 6, 0))
    return hdr + ''.join(chr(63 + int(''.join(map(str, bits[k:k+6])), 2)) for k in range(0, len(bits), 6))
lib = [l.split() for l in open(sys.argv[1]) if l.strip()]
sol = sys.argv[2]
base = sol.split('base=')[1].split()[0]; assign = [tuple(map(int, x.split(':'))) for x in sol.split('assign=')[1].split()[0].split(',')]
nb, badj = g6dec(base)
edges = []; term = {}  # (base vertex, adjacency index) -> new vertex id
nid = 0
for v in range(nb):
    g, p = assign[v]; t, g6, X = int(lib[g][0]), lib[g][5], int(lib[g][6])
    if g6 == '-':
        term.update({(v, i): nid for i in range(3)}); nid += 1; continue
    n, adj = g6dec(g6)
    others = [u for u in range(n) if u != X]; idx = {u: nid + k for k, u in enumerate(others)}
    for a in others:
        for b in adj[a]:
            if b != X and a < b: edges.append((idx[a], idx[b]))
    terms = adj[X]  # sorted: terminal 0,1,2
    for i in range(3): term[(v, i)] = idx[terms[PERMS[p][i]]]
    nid += t
for v in range(nb):
    for i, w in enumerate(badj[v]):
        if v < w:
            j = badj[w].index(v); edges.append((term[(v, i)], term[(w, j)]))
deg = [0] * nid
for a, b in edges: deg[a] += 1; deg[b] += 1
assert all(d == 3 for d in deg) and len(set(map(lambda e: tuple(sorted(e)), edges))) == len(edges), "not simple cubic"
print(g6enc(nid, edges))
