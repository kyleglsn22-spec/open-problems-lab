import sys,ast,itertools
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from hg import tau,f7free
from sp import maxdef
def alltau(E,n,t):
    V=sorted(set(x for e in E for x in e)); res=[]
    for T in itertools.combinations(V,t):
        s=set(T)
        if all(s & set(e) for e in E): res.append(frozenset(T))
    return res
stats={}
for l in open(sys.argv[1]):
    n,m,_,rest=l.split(' ',3); n=int(n); m=int(m); E=ast.literal_eval(rest)
    t=tau(E,n); phi=3*n+2*m-11*t
    if phi>1: continue
    if maxdef(E,n)>-2: continue
    TS=alltau(E,n,t)
    deg={}
    for e in E:
        for v in e: deg[v]=deg.get(v,0)+1
    adj=set()
    for e in E:
        for a,b in itertools.combinations(e,2): adj.add(frozenset((a,b)))
    V=[v for v in deg if deg[v]<=2]
    P=[(a,b) for a,b in itertools.combinations(V,2) if frozenset((a,b)) not in adj]
    nb=0; ns=0
    for P3 in itertools.combinations(P,3):
        S=[set(p) for p in P3]
        if len(S[0]|S[1]|S[2])<6: continue
        hit=lambda I: any(all(T&S[i] for i in I) for T in TS)
        if hit((0,1,2)): continue
        if not (hit((0,1)) and hit((0,2)) and hit((1,2))): continue
        nb+=1
        # build H
        u=max(deg)+1; H=E+[(u,)+tuple(p) for p in P3]
        if not f7free(H): continue
        if maxdef(H,u+1)>-2: continue
        ns+=1; print('SURVIVOR',n,m,t,phi,E,P3)
    if nb: stats[(n,m,t,phi)]=stats.get((n,m,t,phi),0)+nb
print(stats)
