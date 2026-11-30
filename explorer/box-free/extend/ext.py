# extend a box-free n-cube c by `add` new z-layers (n x n x (n+add)); SAT on new layers only
import numpy as np, itertools, sys, time
from pysat.solvers import Cadical153
def load(path,n):
    s=''.join(ch for ch in open(path).read() if ch in '01')
    return np.array([int(ch) for ch in s[:n**3]]).reshape(n,n,n)
def extend(c, add, timeout=None):
    n=c.shape[0]; L=n+add
    var=lambda t,x,y: 1+(t*n+x)*n+y   # new layer t
    cl=[]
    pairs=[(x1,x2) for x1 in range(n) for x2 in range(x1+1,n)]
    ypairs=pairs
    for j in range(n):
        lay=c[:,:,j]
        for g in (0,1):
            for (x1,x2) in pairs:
                both=np.where((lay[x1]==g)&(lay[x2]==g))[0]
                for y1,y2 in itertools.combinations(both.tolist(),2):
                    for t in range(add):
                        s=1 if g==1 else -1
                        cl.append([-s*var(t,x1,y1),-s*var(t,x1,y2),-s*var(t,x2,y1),-s*var(t,x2,y2)])
    for t1,t2 in itertools.combinations(range(add),2):
        for (x1,x2) in pairs:
            for (y1,y2) in ypairs:
                cs=[(x1,y1),(x1,y2),(x2,y1),(x2,y2)]
                cl.append([var(t,x,y) for t in (t1,t2) for x,y in cs])
                cl.append([-var(t,x,y) for t in (t1,t2) for x,y in cs])
    s=Cadical153(bootstrap_with=cl)
    t=time.time(); r=s.solve(); 
    return r, len(cl), time.time()-t, (s.get_model() if r else None)
if __name__=='__main__':
    c=load(sys.argv[1],int(sys.argv[2])); add=int(sys.argv[3])
    for ax in range(3):
        cc=np.moveaxis(c,ax,2)
        r,ncl,dt,m=extend(cc,add)
        print('axis',ax,'add',add,'SAT' if r else 'UNSAT',ncl,'clauses',f'{dt:.1f}s',flush=True)
