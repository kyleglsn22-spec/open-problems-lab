import sys, itertools, networkx as nx
import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from hg import f7free, linear, no3reg
n1=int(sys.argv[1])
def has3reg(E):
    core=list(no3reg(E))
    if not core: return False
    # exact: search subset of core edges with all degrees exactly 3 (on its support)
    core=[tuple(e) for e in core]; m=len(core)
    for r in range(1,m+1):   # small cores only
        for S in itertools.combinations(core,r):
            d={}
            for e in S:
                for v in e: d[v]=d.get(v,0)+1
            if all(x==3 for x in d.values()): return True
    return False
for line in sys.stdin:
    G=nx.from_graph6_bytes(line.strip().encode())
    E=[tuple(sorted(u for u in G[j])) for j in range(n1,G.number_of_nodes())]
    if not f7free(E): print("F7",line.strip()); continue
    if has3reg(E): print("3REG",line.strip()); continue
    print("KTIGHT",E)
