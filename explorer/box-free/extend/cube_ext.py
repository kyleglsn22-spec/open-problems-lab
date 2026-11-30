# Is the box-free n-cube c extendable to (n+1)^3 (one new value on each axis)?  SAT over the new cells.
import numpy as np, itertools, sys, time
from pysat.solvers import Cadical153
def load(path,n):
    s=''.join(ch for ch in open(path).read() if ch in '01')
    return np.array([int(ch) for ch in s[:n**3]]).reshape(n,n,n)
def ext_cube(c, A=(1,1,1), timeout=None, solver_conf=None):
    n=c.shape[0]; dims=[n+a for a in A]
    vid={}
    def lit(x,y,z):
        if x<n and y<n and z<n: return ('c',int(c[x,y,z]))
        k=(x,y,z)
        if k not in vid: vid[k]=len(vid)+1
        return ('v',vid[k])
    cls=set()
    P=[list(itertools.combinations(range(d),2)) for d in dims]
    for xs in P[0]:
        nx= xs[1]>=n
        for ys in P[1]:
            ny= ys[1]>=n
            for zs in P[2]:
                if not (nx or ny or zs[1]>=n): continue
                L=[lit(x,y,z) for x in xs for y in ys for z in zs]
                fixed=[v for t,v in L if t=='c']; vs=[v for t,v in L if t=='v']
                for g in (0,1):
                    if any(f!=g for f in fixed): continue
                    s=1 if g else -1
                    cls.add(tuple(sorted(-s*v for v in vs)))
    S=Cadical153(bootstrap_with=[list(t) for t in cls])
    t=time.time(); r=S.solve(); dt=time.time()-t
    full=None
    if r:
        m=set(l for l in S.get_model() if l>0)
        full=np.zeros(dims,dtype=int); full[:n,:n,:n]=c
        for (x,y,z),v in vid.items(): full[x,y,z]=int(v in m)
    return r,len(vid),len(cls),dt,full
if __name__=='__main__':
    c=load(sys.argv[1],int(sys.argv[2]))
    A=tuple(int(a) for a in sys.argv[3].split(',')) if len(sys.argv)>3 else (1,1,1)
    print(ext_cube(c,A))
