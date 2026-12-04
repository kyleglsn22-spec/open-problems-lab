"""Branching local-picture search for Claim 4.6 (deg r = 3) at weights (15,4,3,0,2)."""
import sys, itertools
from functools import lru_cache
P,A,B,S=15,4,3,2
LINES=[(0,1,2),(0,3,4),(0,5,6),(1,3,5),(2,4,6)]
X_,V1,V2,T=7,8,9,10
def f7copy(E):
    # E: list of frozensets; detect 5-edge template
    inc={}
    for e in E:
        for v in e: inc.setdefault(v,[]).append(e)
    Es=set(E)
    for r,es in inc.items():
        if len(es)<3: continue
        for a,b,c in itertools.combinations(es,3):
            if len((a|b|c))!=7: continue
            A_=sorted(a-{r});B_=sorted(b-{r});C_=sorted(c-{r})
            for i in (0,1):
              for j in (0,1):
                for k in (0,1):
                  if frozenset((A_[i],B_[j],C_[k])) in Es and frozenset((A_[1-i],B_[1-j],C_[1-k])) in Es: return True
    return False
def linear(E):
    seen=set()
    for e in E:
        for p in itertools.combinations(sorted(e),2):
            if p in seen: return False
            seen.add(p)
    return True
def drop(edges, verts_closed, X):
    hit=[e for e in edges if e & X]
    surv=[e for e in edges if not e & X]
    sv=set().union(*surv) if surv else set()
    allv=set().union(*edges)
    gone=[v for v in allv if v not in X and v in verts_closed and v not in sv]
    return A*(len(X)+len(gone))+B*len(hit)
def witness(H, H3, closed, labels, maxr=4):
    for r in range(1,maxr+1):
        for Xs in itertools.combinations(labels,r):
            X=set(Xs)
            if any(v in X for v in (X_,V1,V2)) or True:
                if drop(H,closed,X) >= P*r+S: return ('H',Xs)
            if not (X & {X_,V1,V2}):
                d3=18+drop(H3,closed - {X_,V1,V2},X)
                if d3 >= P*(r+1)+S: return ('H3',Xs)
    return None
stats={'ok':0,'fail':0,'nodes':0}
fails=[]
def search(H, S0, closed, opn, nxt, depth, maxdepth):
    stats['nodes']+=1
    H3=[e for e in H if not (e & {X_,V1,V2})]+[S0]
    labels=sorted(set().union(*H))
    w=witness(H,H3,closed,labels)
    if w: stats['ok']+=1; return True
    if depth>=maxdepth or not opn:
        stats['fail']+=1; fails.append((H,sorted(opn))); return False
    i=min(opn, key=lambda v:(v not in range(7), v))
    ok=True
    # branch 1: i closed
    ok &= search(H,S0,closed|{i},opn-{i},nxt,depth+1,maxdepth)
    # branch 2: new edge at i
    cand=[v for v in labels if v!=i and v not in closed]+[nxt,nxt+1]
    seen=set()
    for a,b in itertools.combinations(cand,2):
        if b==nxt and a<nxt-0 and False: pass
        if a==nxt+1: continue
        e=frozenset((i,a,b))
        key=(a if a<nxt else 'n', b if b<nxt else 'n')
        H2=H+[e]
        if e in H or not linear(H2): continue
        Hs2=[f for f in H2 if not (f & {X_,V1,V2})]
        if f7copy(Hs2): continue
        new=nxt+ (1 if b>=nxt else 0)+(1 if a>=nxt else 0)
        opn2=(opn|{v for v in (a,b)})-closed
        ok &= search(H2,S0,closed,opn2,new,depth+1,maxdepth)
    return ok
def configs():
    for l in range(5):
        Sl=LINES[l]
        for n11 in (False,True):
            pool=list(Sl)+([T] if n11 else [])
            for a1 in itertools.combinations(pool,2):
                for a2 in itertools.combinations(pool,2):
                    if a1>a2: continue
                    if len(set(a1)&set(a2))>1: continue
                    if set(Sl)-set(a1)-set(a2): continue
                    if n11 and T not in a1+a2: continue
                    H=[frozenset(LINES[j]) for j in range(5) if j!=l]+[frozenset((X_,V1,V2)),frozenset((V1,)+a1),frozenset((V2,)+a2)]
                    if not linear(H): continue
                    yield l,a1,a2,H,frozenset(Sl)
md=int(sys.argv[1])
for l,a1,a2,H,S0 in configs():
    closed={0,X_,V1,V2}
    opn=set(range(1,7))|({T} if any(T in e for e in H) else set())
    before=stats['fail']
    search(H,S0,closed,opn,11,0,md)
    print(l,a1,a2,'fails',stats['fail']-before,'nodes',stats['nodes'],flush=True)
print(stats)
import collections
c=collections.Counter()
for H,opn in fails:
    H3=[e for e in H if not (e & {X_,V1,V2})]
    c[(len(opn)==0,)]+=1
print(c)
for H,opn in fails[:5]:
    print(sorted(tuple(sorted(e)) for e in H), opn)
