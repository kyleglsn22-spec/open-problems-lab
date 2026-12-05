import gzip, sys, time, collections, itertools, random
from fractions import Fraction as Fr
from clib import *
from slice import delta
NT=(__import__('os').path.dirname(__import__('os').path.abspath(__file__))+'/../../../tight/results/near_tight_classes.log.gz')
def classes(lo,hi):
    for line in gzip.open(NT,'rt'):
        if not line.startswith('CLASS'): continue
        head,rest=line.split(')',1); cell=tuple(int(x) for x in head.split('(')[1].split(','))
        if not lo<=cell[0]<=hi: continue
        E=[tuple(int(x) for x in t.split('.')) for t in rest.split() if '.' in t]
        if has_q8(E) or has_f7(E): continue
        yield cell,E
# ---------- X1: T*-PM hand counterexample and NW on small near-tight ----------
def star(n,E):
    deg=collections.Counter(v for e in E for v in e)
    nb=collections.defaultdict(set)
    for e in E:
        for a in e: nb[a]|=set(e)-{a}
    D3=[v for v in range(n) if deg[v]==3]
    best=None; res=[]
    for r in range(len(D3)+1):
        for I in itertools.combinations(D3,r):
            if any(q in nb[p] for p,q in itertools.combinations(I,2)): continue
            d=delta(E,I); res.append((r-d,d,I))
    mv=max(v for v,d,I in res)
    return mv,min(d for v,d,I in res if v==mv),min(d for v,d,I in res),res
E=[(0,1,2),(0,3,4),(1,5,6),(2,7,8)]
mv,dmin,dany,res=star(9,E); n=9;m=4;t=tau(E)
print('X1 tree: n',n,'m',m,'tau',t,'slack',3*n+m-9*t,'sparse',sparse(E),'max val',mv,'min delta over ALL I',dany,'tau via star (m-val)/2',(m-mv)/2,
      'T*-PM threshold m+2-2def =',m+2-2*(3*n-3*m))
cnt=collections.Counter()
for cell,E in classes(8,15):
    n=cell[0]
    if max(collections.Counter(v for e in E for v in e).values())>3: continue
    mv,dmin,dany,res=star(n,E); m=len(E)
    assert (m-mv)%2==0 and (m-mv)//2==cell[2],(cell,mv)
    cnt[(cell,'m parity',m%2,'least delta among optimal I',dmin)]+=1
for k in sorted(cnt,key=str): print('X1 NW',k,cnt[k])
# ---------- X2: random / hill-climbed weights against WA' ----------
def wtau(n,E,c):
    best=[sum(c)+1]
    order=sorted(E,key=lambda e:-min(c[v] for v in e))
    def rec(unc,cost,T):
        if cost>=best[0]: return
        if not unc: best[0]=cost; return
        e=unc[0]
        for v in sorted(e,key=lambda v:c[v]):
            rec([f for f in unc if v not in f],cost+c[v],T|{v})
    rec(order,0,frozenset()); return best[0]
rng=random.Random(5); t0=time.time(); worst=None; ntest=0
pool=[(cell,E) for cell,E in classes(8,14)]
pool+= [(cell,E) for i,(cell,E) in enumerate(classes(17,19)) if i%40==0]
print('X2 pool',len(pool))
for cell,E in pool:
    n=cell[0]; deg=collections.Counter(v for e in E for v in e)
    def margin(c): return Fr(sum(c[v]*(9+deg[v]) for v in range(n)),27)-wtau(n,E,c)
    for trial in range(6):
        c=[rng.choice([0,1,1,2,3]) for _ in range(n)]
        cur=margin(c)
        for step in range(60):
            c2=list(c); v=rng.randrange(n); c2[v]=max(0,c2[v]+rng.choice([-1,1,2]))
            if c2==c: continue
            # normalise by total weight to avoid trivial scaling: compare margin/sum
            m2=margin(c2); ntest+=1
            if sum(c2)>0 and m2/max(1,sum(c2))<=cur/max(1,sum(c)): c,cur=c2,m2
            if cur<0: print('*** WA-prime VIOLATION',cell,E,c,cur,flush=True); break
        if worst is None or cur<worst[0]: worst=(cur,cell,c)
    if time.time()-t0>170: print('X2 time cap'); break
print('X2 weight tests',ntest,'least margin found',worst)
# ---------- X5: TERN-TIGHT on leafless slack-1 (12,10,5) ----------
def nullspace3(n,E):
    rows=[[1 if v in e else 0 for v in range(n)] for e in E]; piv=[]; r=0
    for col in range(n):
        p=next((i for i in range(r,len(rows)) if rows[i][col]%3),None)
        if p is None: continue
        rows[r],rows[p]=rows[p],rows[r]; inv=1 if rows[r][col]%3==1 else 2
        rows[r]=[(x*inv)%3 for x in rows[r]]
        for i in range(len(rows)):
            if i!=r and rows[i][col]%3: f=rows[i][col]; rows[i]=[(a-f*b)%3 for a,b in zip(rows[i],rows[r])]
        piv.append(col); r+=1
    free=[c for c in range(n) if c not in piv]
    sols=[]
    for vals in itertools.product(range(3),repeat=len(free)):
        x=[0]*n
        for c,v in zip(free,vals): x[c]=v
        for i,pc in enumerate(piv): x[pc]=(-sum(rows[i][c]*x[c] for c in free))%3
        sols.append(x)
    return r,sols
out=collections.Counter()
for cell,E in itertools.chain(classes(12,12),classes(14,14),classes(17,17)):
    n=cell[0]; s=3*n+len(E)-9*cell[2]
    if s>1: continue
    deg=collections.Counter(v for e in E for v in e)
    leaf=any(sum(1 for v in e if deg[v]==1)>=2 for e in E)   # leaf = edge with two degree-1 points (README usage: leaf point pair)
    leafpt=any(d==1 for d in deg.values())
    r,sols=nullspace3(n,E); best=None
    for x in sols:
        if len(set(x))==1: continue
        assert all(sum(x[v] for v in e)%3==0 for e in E)
        b=x.count(0)+sum(tau([e for e in E if all(x[v]==cc for v in e)]) for cc in (1,2))
        best=b if best is None else min(best,b)
    out[(cell,'deg1 point' if leafpt else 'no deg-1 point','F3 rank deficient' if r<len(E) else 'full rank','equality' if best==cell[2] else 'bound-tau=%d'%(best-cell[2]))]+=1
for k in sorted(out,key=str): print('X5',k,out[k])
