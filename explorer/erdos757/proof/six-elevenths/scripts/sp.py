import networkx as nx
def maxdef(E,n):
    best=-99
    for f in range(len(E)):
        G=nx.DiGraph()
        for i,e in enumerate(E):
            G.add_edge('s',('e',i),capacity=(10**6 if i==f else 1))
            for v in e: G.add_edge(('e',i),('v',v),capacity=10**9)
        for v in set(x for e in E for x in e): G.add_edge(('v',v),'t',capacity=1)
        cut,(S,T)=nx.minimum_cut(G,'s','t')
        F=[i for i in range(len(E)) if ('e',i) in S]; V={v for i in F for v in E[i]}
        best=max(best,len(F)-len(V))
    return best
