# For every affine-box-free g on [8]x[8]x[d]: is the xy-doubled 16x16xd colouring
# c(x,y,z)=g(x%8,y%8,z)+[x>=8]+[y>=8] extendable by one new x and one new y value?  (SAT = some g extends)
# Option 'plain': require only that c (core) is box-free instead of g affine-box-free (weaker hypothesis).
import sys, itertools, time
from pysat.solvers import Cadical153
k=8; d=int(sys.argv[1]); mode=sys.argv[2] if len(sys.argv)>2 else 'aff'
gv=lambda x,y,z: 1+(x*k+y)*d+z
nv=[k*k*d]
extra={}
def lit(x,y,z):
    if x<16 and y<16:
        v=gv(x%k,y%k,z); return -v if ((x>=k)^(y>=k)) else v
    key=(x,y,z)
    if key not in extra: nv[0]+=1; extra[key]=nv[0]
    return extra[key]
cls=set()
for xs in itertools.combinations(range(17),2):
  for ys in itertools.combinations(range(17),2):
    for zs in itertools.combinations(range(d),2):
      L=[lit(x,y,z) for x in xs for y in ys for z in zs]
      for s in (1,-1):
        c=frozenset(s*l for l in L)
        if any(-u in c for u in c): continue
        cls.add(c)
if mode=='aff':
  PAT=[[a^(b*i)^(cc*j)^(dd*l) for i in (0,1) for j in (0,1) for l in (0,1)] for a,b,cc,dd in itertools.product((0,1),repeat=4)]
  for xs in itertools.combinations(range(k),2):
    for ys in itertools.combinations(range(k),2):
      for zs in itertools.combinations(range(d),2):
        L=[gv(x,y,z) for x in xs for y in ys for z in zs]
        for p in PAT: cls.add(frozenset((-l if q else l) for l,q in zip(L,p)))
pat=sys.argv[3]
for z in range(d):
    v=lit(16,16,z); cls.add(frozenset([v if pat[z]=="1" else -v]))
S=Cadical153(bootstrap_with=[list(c) for c in cls])
t=time.time(); r=S.solve(); print('d',d,mode,pat,'SAT' if r else 'UNSAT',len(cls),'clauses',f'{time.time()-t:.1f}s',flush=True)
