"""Verify an edge list (as printed by gamma_anneal) from scratch: 2-degenerate, no cycle of length 4, 8, 16, 32, 64.
Exact: enumerates cycles by DFS from each smallest vertex.  Usage: python3 verify_gamma.py file"""
import sys
sys.setrecursionlimit(10000)
lines = open(sys.argv[1]).read().split('\n')
h = int(lines[0].split()[0].split('=')[1])
E = [tuple(map(int, l.split())) for l in lines[1:] if l.strip()]
adj = {v: set() for v in range(h)}
for a, b in E: adj[a].add(b); adj[b].add(a)
alive = set(range(h)); deg_ok = True
while alive:
    v = next((u for u in alive if len(adj[u] & alive) <= 2), None)
    if v is None: deg_ok = False; break
    alive.remove(v)
bad = set(); P = {4, 8, 16, 32, 64}
def go(s, u, path, onp):
    for w in adj[u]:
        if w == s and len(path) >= 3 and len(path) in P: bad.add(len(path))
        elif w > s and w not in onp:
            onp.add(w); path.append(w); go(s, w, path, onp); path.pop(); onp.discard(w)
for s in range(h): go(s, s, [s], {s})
print(f"h={h} e={len(E)} 2h-e={2*h-len(E)} two_degenerate={deg_ok} forbidden_cycle_lengths_found={sorted(bad)}")
