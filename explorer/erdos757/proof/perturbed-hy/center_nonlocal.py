import itertools
F7L=[(0,1,2),(0,3,4),(0,5,6),(1,3,5),(2,4,6)]
A,B,C,S=4009,3990,983,1021
def gadget(l,a,b):
    E=[frozenset(F7L[i]) for i in range(5) if i!=l]; L=F7L[l]
    E+=[frozenset({7,8,9}),frozenset({8}|(set(L)-{b})),frozenset({9}|(set(L)-{a}))]; return E
G=gadget(4,4,6)  # f=(0,1,2)
# x=10; edges {7,10,11},{10,12,13},{10,14,15}; outside vertex u in 11..15 has extra degree k_u (fresh edges, fresh far vertices 'F' never removed)
def run(ku):
    E=list(G)+[frozenset({7,10,11}),frozenset({10,12,13}),frozenset({10,14,15})]
    nf=100
    for u,k in ku.items():
        for _ in range(k): E.append(frozenset({u,nf,nf+1})); nf+=2
    far=set(range(100,nf)); keep={0,1,2}|far   # f-vertices and far vertices persist
    cand=[v for v in range(16) if v not in (0,1,2)]
    best=None
    for k in range(1,7):
        for X in itertools.combinations(cand,k):
            Xs=set(X); rem=[e for e in E if not e&Xs]
            alive=set().union(*rem)|keep
            V=set().union(*E)
            dn=len(V-alive); dm=len(E)-len(rem)
            deg={}
            for e in rem:
                for v in e: deg[v]=deg.get(v,0)+1
            dh=sum(1 for e in rem if all(deg[v]==1 and v not in keep for v in e))
            d=A*dn+B*dm-C*dh-17000*k
            if best is None or d>best[0]: best=(d,X,dn,dm,dh)
    return best
for ks in itertools.product([1,2],repeat=5):
    ku=dict(zip([11,12,13,14,15],ks))
    print(ks,run(ku))
