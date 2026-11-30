# Joint SAT: doubled 2k-cube (f arbitrary affine-box-free k-block) extended by A=(ax,ay,az) extra values per axis.
import itertools, sys, time
from pysat.solvers import Cadical153
k=int(sys.argv[1]); A=tuple(int(a) for a in sys.argv[2].split(',')); n=2*k
dims=[n+a for a in A]
fv=lambda x,y,z: 1+(x*k+y)*k+z
extra={}
def lit(x,y,z):
    if x<n and y<n and z<n:
        v=fv(x%k,y%k,z%k); return -v if ((x>=k)^(y>=k)^(z>=k)) else v
    key=(x,y,z)
    if key not in extra: extra[key]=k**3+1+len(extra)
    return extra[key]
cls=set()
P=[list(itertools.combinations(range(d),2)) for d in dims]
t0=time.time()
for xs in P[0]:
    for ys in P[1]:
        for zs in P[2]:
            L=[lit(x,y,z) for x in xs for y in ys for z in zs]
            for s in (1,-1):
                c=frozenset(s*l for l in L)
                if any(-u in c for u in c): continue
                cls.add(c)
print('clauses',len(cls),'extra vars',len(extra),f'gen {time.time()-t0:.0f}s',flush=True)
S=Cadical153(bootstrap_with=[list(c) for c in cls])
t=time.time(); r=S.solve(); print(A,'SAT' if r else 'UNSAT',f'{time.time()-t:.1f}s',flush=True)
