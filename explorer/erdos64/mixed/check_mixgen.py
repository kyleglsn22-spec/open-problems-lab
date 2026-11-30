"""Independent filter for mixgen validation (shares no code with mixgen.c).

Reads graph6 lines on stdin.  Usage: check_mixgen.py FORBIDDEN [s5]
FORBIDDEN is a comma list of cycle lengths or "none".  Prints counts of graphs that
avoid the forbidden lengths ('forb'), satisfy the structure rules M1-M4 (plus M5 = no
proper subgraph of minimum degree 3, if 's5' is given) ('struct'), and both.
"""
import sys
class G_:
    def __init__(s,adj): s.adj=adj
    def __iter__(s): return iter(range(len(s.adj)))
    def __getitem__(s,v): return s.adj[v]
    def degree(s,v): return len(s.adj[v])
    def number_of_nodes(s): return len(s.adj)
    def number_of_edges(s): return sum(len(a) for a in s.adj)//2
    def edges(s): return [(u,v) for u in range(len(s.adj)) for v in s.adj[u] if u<v]
def from_g6(line):
    b=[c-63 for c in line.encode()]
    n=b[0]; bits=[]
    for x in b[1:]:
        for k in range(5,-1,-1): bits.append((x>>k)&1)
    adj=[set() for _ in range(n)]; t=0
    for j in range(1,n):
        for i in range(j):
            if bits[t]: adj[i].add(j); adj[j].add(i)
            t+=1
    return G_(adj)
def has_cycle_len(G,L):
    # simple DFS search for a cycle of length L
    nodes=sorted(G)
    for s in nodes:
        # cycles whose min vertex is s
        stack=[(s,[s])]
        def dfs(u,path,seen):
            if len(path)==L:
                return s in G[u]
            for w in G[u]:
                if w>s and w not in seen:
                    seen.add(w); path.append(w)
                    if dfs(w,path,seen): return True
                    path.pop(); seen.discard(w)
            return False
        if dfs(s,[s],{s}): return True
    return False
def struct(G):
    n=G.number_of_nodes(); m=G.number_of_edges()
    H={v for v in G if G.degree(v)>=4}
    if any(G.degree(u)>=4 and G.degree(v)>=4 for u,v in G.edges()): return False
    for v in G:
        if G.degree(v)==3 and all(G.degree(w)>=4 for w in G[v]): return False
    if m>2*n-2: return False
    if 3*len(H)>n-3: return False
    if S5 and not s5(G): return False
    return True
def s5(G):
    # no proper subgraph with min degree >=3: for every vertex x, the 3-core of G-x is empty
    n=G.number_of_nodes()
    for x in G:
        alive=set(G)-{x}
        deg={v:len(G[v]&alive) for v in alive}
        changed=True
        while changed:
            changed=False
            for v in list(alive):
                if deg[v]<3:
                    alive.discard(v); changed=True
                    for w in G[v]:
                        if w in alive: deg[w]-=1
        if alive: return False
    return True
S5=len(sys.argv)>2
forbs=[int(x) for x in sys.argv[1].split(',')] if sys.argv[1]!='none' else []
cnt={'all':0,'forb':0,'struct':0,'both':0}
for line in sys.stdin:
    G=from_g6(line.strip())
    cnt['all']+=1
    f=not any(has_cycle_len(G,L) for L in forbs)
    s=struct(G)
    cnt['forb']+=f; cnt['struct']+=s; cnt['both']+=f and s
print(cnt)
