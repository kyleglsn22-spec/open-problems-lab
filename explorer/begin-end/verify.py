import itertools
from search import odd_induced_cycles, stable_sets, has_sbe, blocking
arcs=[(0, 4), (0, 5), (1, 7), (2, 4), (2, 5), (3, 1), (3, 7), (4, 0), (4, 1), (4, 2), (6, 2), (6, 3), (7, 3), (7, 5)]
n=8
st={}
for u,v in arcs:
    a,b=min(u,v),max(u,v); s=1 if u<v else 2
    st[(a,b)]=st.get((a,b),0)|s
adj={u:set() for u in range(n)}
for u,v in arcs: adj[u].add(v); adj[v].add(u)
al,maxS=stable_sets(n,adj)
cyc=odd_induced_cycles(n,adj)
print("alpha",al,"#max stable",len(maxS),"odd induced cycles",len(cyc),"blocking any",any(blocking(c,st) for c in cyc))
print("max stable sets failing BE:",[S for S in maxS if not has_sbe(n,S,st)])
print("edges",sorted({tuple(sorted(e)) for e in arcs}), "digons",[k for k,v in st.items() if v==3])
# minimality: every proper induced subdigraph BE?
def sub_ok(V):
    idx={v:i for i,v in enumerate(V)}; m=len(V)
    st2={}; adj2={i:set() for i in range(m)}
    for (a,b),s in st.items():
        if a in idx and b in idx:
            i,j=idx[a],idx[b]
            if i<j: st2[(i,j)]=s
            else: st2[(j,i)]={1:2,2:1,3:3}[s]
            adj2[i].add(j); adj2[j].add(i)
    _,mS=stable_sets(m,adj2)
    return all(has_sbe(m,S,st2) for S in mS)
print("all proper induced subdigraphs BE:", all(sub_ok(V) for k in range(1,n) for V in itertools.combinations(range(n),k)))
