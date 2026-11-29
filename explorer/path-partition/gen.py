import itertools, random, sys, time, functools
import numpy as np
from scipy.optimize import linprog
from multiprocessing import Pool
from enumcl import enum
def cliques(col,m):
    cl=[]
    for k in range(4):
        seen=set()
        for v in range(m):
            if v in seen: continue
            C=[v]+[u for u in range(m) if u!=v and col[(min(u,v),max(u,v))]==k]
            seen|=set(C); cl.append((k,tuple(sorted(C))))
    return cl
class Base:
    def __init__(s,col,m):
        s.m=m; s.cl=cliques(col,m); s.cache={}
    def sels(s,sup):
        if sup in s.cache: return s.cache[sup]
        out=[]; supset=set(sup)
        useful=[j for j,(k,C) in enumerate(s.cl) if set(C)&supset]
        for S in itertools.combinations_with_replacement(useful,4):
            cov=set()
            for j in S: cov|=set(s.cl[j][1])
            if supset<=cov: out.append(S)
        s.cache[sup]=out; return out
    def lpfeas(s,sizes,ic,S):
        var=[(i,X) for i,j in enumerate(S) for X in s.cl[j][1]]
        Aeq=[];beq=[];Aub=[];bub=[]
        for X in range(s.m):
            row=[1 if v[1]==X else 0 for v in var]
            if any(row): Aeq.append(row); beq.append(sizes[X])
            elif sizes[X]>0: return False
        for i,j in enumerate(S):
            k=s.cl[j][0]
            for X in s.cl[j][1]:
                if ic[X]==k: continue
                Aub.append([(2 if v==(i,X) else 0)-(1 if v[0]==i else 0) for v in var]); bub.append(1)
        r=linprog(np.zeros(len(var)),A_ub=np.array(Aub) if Aub else None,b_ub=bub or None,A_eq=np.array(Aeq),b_eq=beq,bounds=(0,None),method='highs')
        return r.status==0
    def good(s,sizes,ic):
        sup=tuple(X for X in range(s.m) if sizes[X]>0)
        return not any(s.lpfeas(sizes,ic,S) for S in s.sels(sup))
def descend(B,s,ic,rng):
    s=list(s); improved=True
    while improved:
        improved=False
        moves=[(X,None) for X in range(B.m)]+[(X,Y) for X in range(B.m) for Y in range(B.m) if X!=Y]
        rng.shuffle(moves)
        for X,Y in moves:
            t=list(s)
            if Y is None: t[X]-= max(1,t[X]//4) if rng.random()<0.5 else 1
            else: t[X]-=2; t[Y]+=1
            if min(t)<0 or sum(t)==0: continue
            if B.good(t,ic): s=t; improved=True; break
    return s
def work(arg):
    m,idx,col=arg; B=Base(col,m); rng=random.Random(idx); best=None; t0=time.time()
    while time.time()-t0<TL:
        ic=[rng.randint(0,3) for _ in range(m)] if best is None or rng.random()<0.3 else list(best[1])
        if best is None or rng.random()<0.3:
            s=[rng.choice([1,1,rng.randint(1,10),rng.randint(5,40)]) for _ in range(m)]
        else:
            s=list(best[0])
            for _ in range(rng.randint(1,3)): s[rng.randrange(m)]+=rng.randint(1,10)
        if not B.good(s,ic): continue
        s=descend(B,s,ic,rng)
        if best is None or sum(s)<sum(best[0]): best=(s,ic)
    return m,idx,best
TL=float(sys.argv[2]) if len(sys.argv)>2 else 20
if __name__=='__main__':
    m=int(sys.argv[1]); cols=enum(m)
    cols=[c for c in cols if len(set(c.values()))==4]
    print('bases',len(cols),flush=True)
    with Pool(4) as p:
        for m,idx,best in p.imap_unordered(work,[(m,i,c) for i,c in enumerate(cols)]):
            print(m,idx,sum(best[0]) if best else None,best,flush=True)
