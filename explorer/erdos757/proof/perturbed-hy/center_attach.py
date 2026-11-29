import itertools
F7L=[(0,1,2),(0,3,4),(0,5,6),(1,3,5),(2,4,6)]
A,B,C,S=4009,3990,983,1021
def gadget(l,a,b):
    E=[frozenset(F7L[i]) for i in range(5) if i!=l]
    L=F7L[l]
    E+=[frozenset({7,8,9}),frozenset({8}|(set(L)-{b})),frozenset({9}|(set(L)-{a}))]
    return E
out=[]
for l in range(5):
 for a in F7L[l]:
  for b in F7L[l]:
   if a==b: continue
   G=gadget(l,a,b)
   for f in G:
    if f&{7,8,9}: continue
    rest=[g for g in G if g!=f and g!=frozenset({7,8,9})]
    if any(all(set(T)&g for g in rest) for T in itertools.combinations(range(10),2)): continue
    # H: gadget + edge X1={x,7,w}, x has 2 more outside edges, f vertices have outside edges (never touched)
    # outside: 'x' node 10, w 11. Inner vertices: not in f.
    E=list(G)+[frozenset({7,10,11})]
    outdeg={v:3 for v in f}  # f vertices: always keep (outside edges)
    inner=[v for v in range(12) if v not in f]
    best=None
    for k in range(1,6):
     for X in itertools.combinations(inner,k):
      Xs=set(X)
      rem=[e for e in E if not (e&Xs)]
      dm=len(E)-len(rem)+(2 if 10 in Xs else 0)
      alive=set().union(*rem) if rem else set()
      alive|=set(f)
      if 11 not in Xs: alive.add(11)   # w has unknown other edges: assume stays (conservative)
      dn=sum(1 for v in range(12) if v not in alive)
      # isolated edges created: rem edge with all vertices deg 1 in rem, f vertices have outside edges
      dh=0
      for e in rem:
        if all(sum(v in g for g in rem)==1 and v not in f and v!=11 for v in e): dh+=1
      drop=A*dn+B*dm-C*dh-17000*k
      if best is None or drop>best[0]: best=(drop,X,dn,dm,dh)
    out.append((l,a,b,tuple(sorted(f)),best))
for o in out: print(o)
print('min best drop',min(o[4][0] for o in out),'need',S)
