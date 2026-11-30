# General bipartite blow-up path-partition RELAXATION (exact when every colour component is a biclique).
# X classes 0..m-1 sizes s; Y types f (tuple len m of colours) sizes t. Returns True if the relaxation admits <=k paths.
# If it returns False, every partition into monochromatic paths needs > k paths (valid certificate).
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
def components(m, types, ncol=4):
    comps=[]; biclique=True
    for c in range(ncol):
        # union-find over nodes ('x',i) and ('y',f)
        par={}
        def fd(a):
            while par.setdefault(a,a)!=a: a=par[a]
            return a
        for i in range(m): fd(('x',i))
        for f in types:
            fd(('y',f))
            for i in range(m):
                if f[i]==c: par[fd(('y',f))]=fd(('x',i))
        groups={}
        for node in list(par): groups.setdefault(fd(node),[]).append(node)
        for g in groups.values():
            X=[i for (k,i) in g if k=='x']; Y=[f for (k,f) in g if k=='y']
            if any(f[i]!=c for i in X for f in Y): biclique=False
            comps.append((c,X,Y))
    return comps,biclique
def partitionable(s, types, k, ncol=4, ret=False):
    types={f:v for f,v in types.items() if v>0}
    m=len(s); comps,bic=components(m,types,ncol)
    T=list(types)
    # variable indexing
    idx={}
    def V(key):
        if key not in idx: idx[key]=len(idx)
        return idx[key]
    cons=[]
    cons.append(({V(('m',j)):1 for j in range(len(comps))},0,k))
    for i in range(m): cons.append(({V(('A',i,c)):1 for c in range(ncol)},s[i],s[i]))
    for f in T: cons.append(({V(('z',f,c)):1 for c in range(ncol)},types[f],types[f]))
    BIG=sum(s)+sum(types.values())+1
    for j,(c,X,Y) in enumerate(comps):
        d={}
        for i in X: d[V(('A',i,c))]=1
        for f in Y: d[V(('z',f,c))]=-1
        d1=dict(d); d1[V(('m',j))]=-1; cons.append((d1,-np.inf,0))
        d2={a:-b for a,b in d.items()}; d2[V(('m',j))]=-1; cons.append((d2,-np.inf,0))
        d3={a:1 for a in d}; d3[V(('m',j))]=-BIG; cons.append((d3,-np.inf,0))
    N=len(idx); Am=np.zeros((len(cons),N)); lo=[];hi=[]
    for r,(d,l,h) in enumerate(cons):
        for a,b in d.items(): Am[r,a]+=b
        lo.append(l);hi.append(h)
    r=milp(np.zeros(N),constraints=LinearConstraint(Am,lo,hi),integrality=np.ones(N),bounds=Bounds(0,np.inf))
    return (r.status==0) if not ret else (r.status==0,bic)
def minpaths(s, types, ncol=4, lp=False):
    """Min number of paths in the relaxation (lower bound on true min; exact for biclique components)."""
    types={f:v for f,v in types.items() if v>0}
    m=len(s); comps,bic=components(m,types,ncol)
    T=list(types); idx={}
    def V(key):
        if key not in idx: idx[key]=len(idx)
        return idx[key]
    cons=[]
    for i in range(m): cons.append(({V(('A',i,c)):1 for c in range(ncol)},s[i],s[i]))
    for f in T: cons.append(({V(('z',f,c)):1 for c in range(ncol)},types[f],types[f]))
    BIG=sum(s)+sum(types.values())+1
    for j,(c,X,Y) in enumerate(comps):
        d={}
        for i in X: d[V(('A',i,c))]=1
        for f in Y: d[V(('z',f,c))]=-1
        if not d: continue
        d1=dict(d); d1[V(('m',j))]=-1; cons.append((d1,-np.inf,0))
        d2={a:-b for a,b in d.items()}; d2[V(('m',j))]=-1; cons.append((d2,-np.inf,0))
        d3={a:1 for a in d}; d3[V(('m',j))]=-BIG; cons.append((d3,-np.inf,0))
    N=len(idx); Am=np.zeros((len(cons),N)); lo=[];hi=[]
    for r,(d,l,h) in enumerate(cons):
        for a,b in d.items(): Am[r,a]+=b
        lo.append(l);hi.append(h)
    cost=np.zeros(N)
    for key,v in idx.items():
        if key[0]=='m': cost[v]=1
    r=milp(cost,constraints=LinearConstraint(Am,lo,hi),integrality=(np.zeros(N) if lp else np.ones(N)),bounds=Bounds(0,np.inf))
    return round(r.fun) if not lp else r.fun
