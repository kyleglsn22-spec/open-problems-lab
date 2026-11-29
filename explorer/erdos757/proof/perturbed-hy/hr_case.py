import itertools
import p2_cert as c
c.DIV=2   # Claim 4 context: H may have other leaves, so only floor(N/2) is sound
P,S=17000,1021
x,v1,v2,z=10,11,12,13
base=[frozenset(s) for s in [(0,1,2),(0,3,4),(0,5,6),(1,3,5)]]
res=[]
for a,b,cc in itertools.permutations([2,4,6]):
  for zz in [z,1,3,5]:
    E=base+[frozenset({x,v1,v2}),frozenset({v1,a,zz}),frozenset({v2,b,cc})]
    if any(len(p&q)>1 for p,q in itertools.combinations(E,2)): continue
    D={}
    for e in E:
        for v in e: D[v]=D.get(v,0)+1
    if max(D.values())>3: continue
    if zz==z:
        for od in (1,2):
            bv=c.best(E,{z:od},kmax=6); res.append(('z out',a,b,cc,od,bv))
    else:
        V=set().union(*E); n,m=len(V),len(E)
        h=0; t=None
        for k in range(len(V)+1):
            if any(all(set(T)&e for e in E) for T in itertools.combinations(V,k)): t=k;break
        res.append(('closed',a,b,cc,zz,n,m,t,4009*n+3990*m-P*t))
for r in res: print(r)
