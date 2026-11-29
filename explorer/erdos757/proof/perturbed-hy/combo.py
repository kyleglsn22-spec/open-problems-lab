import itertools
F7L=[(0,1,2),(0,3,4),(0,5,6),(1,3,5),(2,4,6)]
A,B,C,S=4009,3990,983,1021
def gadget(l,a,b,off=0):
    E=[frozenset(F7L[i]) for i in range(5) if i!=l]; L=F7L[l]
    E+=[frozenset({7,8,9}),frozenset({8}|(set(L)-{b})),frozenset({9}|(set(L)-{a}))]
    return [frozenset(v+off for v in e) for e in E]
def best_del(E,keep,cand,kmax):
    V=set().union(*E); best=None
    for k in range(1,kmax+1):
        for X in itertools.combinations(cand,k):
            Xs=set(X); rem=[e for e in E if not e&Xs]
            alive=(set().union(*rem) if rem else set())|keep
            deg={}
            for e in rem:
                for v in e: deg[v]=deg.get(v,0)+1
            dh=sum(1 for e in rem if all(deg[v]==1 and v not in keep for v in e))
            d=A*len(V-alive)+B*(len(E)-len(rem))-C*dh-17000*k
            if best is None or d>best[0]: best=(d,X)
    return best
G1=gadget(4,4,6)            # pendant at 7 via centre line (0,1,2); 1,2 get outside edges
x=50
base=G1+[frozenset({1,90,91}),frozenset({2,92,93})]
far={0,1,2,90,91,92,93}|set(range(200,260))
# (a) w = leaf of an H10 component (offset 20, leaf 27)
for (l,a,b) in [(0,1,2),(4,4,6),(3,1,3)]:
    G2=gadget(l,a,b,20)
    E=base+G2+[frozenset({7,x,27}),frozenset({x,60,61}),frozenset({x,62,63}),
               frozenset({60,200,201}),frozenset({61,202,203}),frozenset({62,204,205}),frozenset({63,206,207})]
    keep=far|{60,61,62,63}
    cand=[3,4,5,6,8,9,x]+list(range(20,30))
    print('H10 comp',(l,a,b),best_del(E,keep,cand,8))
# (b) w = leaf of a second centre-line pendant
G2=gadget(4,4,6,20)
E=base+G2+[frozenset({21,94,95}),frozenset({22,96,97}),frozenset({7,x,27}),frozenset({x,60,61}),frozenset({x,62,63}),
           frozenset({60,200,201}),frozenset({61,202,203}),frozenset({62,204,205}),frozenset({63,206,207})]
keep=far|{20,21,22,94,95,96,97,60,61,62,63}
cand=[3,4,5,6,8,9,x,23,24,25,26,28,29]
print('two pendants',best_del(E,keep,cand,7))
