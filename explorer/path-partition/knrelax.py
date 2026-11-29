# Relaxation for path partitions of blow-ups of a 4-coloured K_m (classes X with sizes, inside colour ic[X]).
# Valid lower bound on the true min number of monochromatic paths for ANY base colouring; exact for clique-union bases.
import itertools, numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
def comps(m, col, ic, sizes, ncol=4):
    out=[]
    for c in range(ncol):
        par=list(range(m))
        def fd(a):
            while par[a]!=a: a=par[a]
            return a
        for (u,v),k in col.items():
            if k==c and sizes[u] and sizes[v]: par[fd(u)]=fd(v)
        g={}
        for X in range(m):
            if sizes[X]: g.setdefault(fd(X),[]).append(X)
        for K in g.values():
            # c-independent class sets U within K
            ind=[X for X in K if ic[X]!=c]
            Us=[]
            for r in range(1,len(ind)+1):
                for U in itertools.combinations(ind,r):
                    if all(col[(min(a,b),max(a,b))]!=c for a,b in itertools.combinations(U,2)): Us.append(U)
            out.append((c,K,Us))
    return out
def minpaths(m,col,ic,sizes,ncol=4,cap=None):
    cs=comps(m,col,ic,sizes,ncol); idx={}
    def V(k):
        if k not in idx: idx[k]=len(idx)
        return idx[k]
    cons=[]
    for X in range(m):
        if sizes[X]: cons.append(({V(('A',X,c)):1 for c in range(ncol)},sizes[X],sizes[X]))
    BIG=sum(sizes)+1
    for j,(c,K,Us) in enumerate(cs):
        mk=V(('m',j))
        for U in Us:
            d={V(('A',X,c)):(1 if X in U else -1) for X in K}; d[mk]=-1; cons.append((d,-np.inf,0))
        d={V(('A',X,c)):1 for X in K}; d[mk]=-BIG; cons.append((d,-np.inf,0))
    N=len(idx); Am=np.zeros((len(cons),N)); lo=[];hi=[]
    for r,(d,l,h) in enumerate(cons):
        for a,b in d.items(): Am[r,a]+=b
        lo.append(l); hi.append(h)
    cost=np.array([1.0 if k[0]=='m' else 0 for k in idx])
    if cap is not None:
        Am=np.vstack([Am,cost]); lo.append(0); hi.append(cap)
        r=milp(np.zeros(N),constraints=LinearConstraint(Am,lo,hi),integrality=np.ones(N),bounds=Bounds(0,np.inf))
        return r.status==0
    r=milp(cost,constraints=LinearConstraint(Am,lo,hi),integrality=np.ones(N),bounds=Bounds(0,np.inf))
    return round(r.fun)
L='ABCDEFGHI'
TRI={0:['ABC','DEF','GHI'],1:['ADG','BEH','CFI'],2:['AEI','BFG','CDH'],3:['AFH','BDI','CEG']}
AG={}
for c,ts in TRI.items():
    for t in ts:
        for a,b in itertools.combinations(t,2):
            u,v=sorted((L.index(a),L.index(b))); AG[(u,v)]=c
if __name__=='__main__':
    ic=[x-1 for x in [1,1,2,3,4,2,2,3,4]]
    print(minpaths(9,AG,ic,[4,17,4,1,1,4,1,22,10]))
    for X in range(9):
        s=[4,17,4,1,1,4,1,22,10]; s[X]-=1; print(L[X],minpaths(9,AG,ic,s),end=' ')
    print(); print('liu-wu',minpaths(9,AG,[x-1 for x in [3,2,1,3,3,3,3,3,4]],[4,32,17,1,1,4,1,35,23]))
