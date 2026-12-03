from clib import *
import collections, itertools, functools, sys
def val(E,I):
    I=set(I); R=[e for e in E if not set(e)&I]
    nR=len(R); adj=[0]*nR
    for i in range(nR):
        for j in range(nR):
            if i!=j and set(R[i])&set(R[j]): adj[i]|=1<<j
    @functools.lru_cache(None)
    def nu(mask):
        if not mask: return 0
        i=(mask&-mask).bit_length()-1; rest=mask&~(1<<i)
        b=nu(rest); cand=adj[i]&rest
        while cand:
            j=(cand&-cand).bit_length()-1; cand&=cand-1
            b=max(b,1+nu(rest&~(1<<j)))
        return b
    v=nu((1<<nR)-1)
    return len(I)-(nR-2*v)
def check(E,n,h,name):
    deg=collections.Counter(v for e in E for v in e)
    k=(n-2)//9
    print(name,'n',n,'m',len(E),'k',k,'degs',sorted(collections.Counter(deg.values()).items()),'pts',len(deg))
    print(' linear',linear(E),'f7',has_f7(E),'q8',has_q8(E),'circuit',is_circuit(E))
    nb=collections.defaultdict(set)
    for e in E:
        for a in e: nb[a]|=set(e)-{a}
    I=set(range(h)); D3=[v for v in range(n) if deg[v]==3]
    print(' I indep',all(not (nb[a]&I) for a in I),'all deg3',all(deg[a]==3 for a in I),
          'maximal',all(nb[y]&I for y in D3 if y not in I))
    v0=val(E,I); print(' val(I)',v0,'k-1',k-1,'k+1',k+1)
    better=[]
    for out in [()]+[(x,) for x in sorted(I)]:
        J=I-set(out)
        for inn in [()]+[(y,) for y in D3 if y not in J and not nb[y]&J]:
            K=J|set(inn)
            if K==I: continue
            vk=val(E,K)
            if (vk,len(K))>(v0,len(I)): better.append((out,inn,vk))
    print(' (1,1) improving moves:',len(better),better[:3])
    t=tau(E); print(' tau',t,'4k',4*k)
    # (2,0)
    b20=[(a,b) for a,b in itertools.combinations(sorted(I),2) if val(E,I-{a,b})>v0]
    print(' (2,0) improving pairs:',len(b20))
E=parse("""(10,11,12) (13,14,15) (16,17,18) (19,20,21) (22,23,24) (25,26,27) (28,29,30) (0,31,34) (0,18,25) (0,11,17)
  (1,34,36) (1,21,23) (1,14,17) (2,32,37) (2,19,30) (2,12,23) (3,35,36) (3,16,28) (3,18,27) (4,33,37) (4,13,30)
  (4,12,26) (5,33,35) (5,20,22) (5,25,29) (6,31,32) (6,10,29) (6,16,24) (7,33,34) (7,15,26) (7,14,20) (8,32,35)
  (8,11,27) (8,15,22) (9,36,37) (9,21,24) (9,13,31)""")
check(E,38,10,'packet circuit')
import re
for fn,n,h in (((__import__('os').path.dirname(__import__('os').path.abspath(__file__))+'/../seat-scripts/b/sat38.txt'),38,10),((__import__('os').path.dirname(__import__('os').path.abspath(__file__))+'/../seat-scripts/b/sat56.txt'),56,15)):
    for li,line in enumerate(open(fn)):
        E=parse(line)
        if E: check(E,n,h,fn+'#%d'%li)
