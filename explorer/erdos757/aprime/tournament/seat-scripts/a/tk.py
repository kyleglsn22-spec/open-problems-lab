import gzip, itertools, sys
comb=itertools.combinations
CAT=(__import__('os').path.dirname(__import__('os').path.abspath(__file__))+'/../../../../tight/results/near_tight_classes.log.gz')
def load(path=CAT):
    for l in gzip.open(path,'rt'):
        if not l.startswith('CLASS'): continue
        a=l.replace('(','').replace(')','').replace(',','').split()
        n,m,t=map(int,a[1:4])
        yield n,m,t,a[5],a[6],[tuple(map(int,x.split('.'))) for x in a if x.count('.')==2]
def bits(c): return sum(1<<u for u in c)
def pc(x): return bin(x).count('1')
def min_trans(masks,pts):
    for k in range(len(pts)+1):
        out=[b for c in comb(pts,k) for b in [bits(c)] if all(b&mm for mm in masks)]
        if out: return k,out
def tau(masks,pts): return min_trans(masks,pts)[0]
def linear(E):
    seen=set()
    for e in E:
        for p in comb(sorted(e),2):
            if p in seen: return False
            seen.add(p)
    return True
def has_q8(E):
    # two points x,y each with three edges whose other pairs partition the same 6-set
    V=sorted({v for e in E for v in e}); at={v:[set(e)-{v} for e in E if v in e] for v in V}
    for x,y in comb(V,2):
        for tx in comb(at[x],3):
            W=set().union(*tx)
            if len(W)!=6 or y in W: continue
            for ty in comb(at[y],3):
                if set().union(*ty)==W and x not in W: return True
    return False
def has_f7(E):
    # pencil 012,034,056 at c + two disjoint transversals 135,246
    V=sorted({v for e in E for v in e}); Es=[frozenset(e) for e in E]; at={v:[frozenset(e)-{v} for e in Es if v in e] for v in V}
    for c in V:
        for tr in comb(at[c],3):
            W=set().union(*tr)
            if len(W)!=6: continue
            tv=[e for e in Es if e<=W and all(len(e&p)==1 for p in tr)]
            for a,b in comb(tv,2):
                if not a&b: return True
    return False
def tight_sets(masks,pts,minsize=4,contain=0):
    out=[]
    n=len(pts)
    for r in range(minsize,n+1):
        for c in comb(pts,r):
            S=bits(c)
            if S&contain!=contain: continue
            if sum(1 for mm in masks if mm&S==mm)>=r-2: out.append(S)
    return out
def sparse(E):
    V=sorted({v for e in E for v in e}); idx={v:i for i,v in enumerate(V)}; n=len(V)
    masks=[bits(idx[v] for v in e) for e in E]
    # incremental Hall-type: check all subsets via counting, n<=20
    import numpy as np
    cnt=np.zeros(1<<n,dtype=np.int16)
    for mm in masks: cnt[mm]+=1
    for i in range(n):
        b=1<<i
        v=cnt.reshape(-1,2*b)
        v[:,b:]+=v[:,:b]
    size=np.zeros(1<<n,dtype=np.int16)
    for i in range(n):
        b=1<<i
        v=size.reshape(-1,2*b); v[:,b:]+=1
    bad=(cnt>size-2)&(size>=2)
    return not bad.any()
