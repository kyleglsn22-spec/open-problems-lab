# All g affine-box-free on [8]x[8]x[d]; xy-doubled 16x16xd core; new x, new y, corner column fixed to argv[3].
# Valid symmetry breaking: per-residue slice flips => g(r,0,0)=0, g(0,s,0)=0; residue perms (r,s>=1) => double-lex.
import sys, itertools, time
from pysat.solvers import Cadical153
k=8; d=int(sys.argv[1]); pat=sys.argv[3]
gv=lambda x,y,z: 1+(x*k+y)*d+z
nv=[k*k*d]; extra={}
def new():
    nv[0]+=1; return nv[0]
def lit(x,y,z):
    if x<16 and y<16:
        v=gv(x%k,y%k,z); return -v if ((x>=k)^(y>=k)) else v
    key=(x,y,z)
    if key not in extra: extra[key]=new()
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
PAT=[[a^(b*i)^(cc*j)^(dd*l) for i in (0,1) for j in (0,1) for l in (0,1)] for a,b,cc,dd in itertools.product((0,1),repeat=4)]
for xs in itertools.combinations(range(k),2):
  for ys in itertools.combinations(range(k),2):
    for zs in itertools.combinations(range(d),2):
      L=[gv(x,y,z) for x in xs for y in ys for z in zs]
      for p in PAT: cls.add(frozenset((-l if q else l) for l,q in zip(L,p)))
cls=[list(c) for c in cls]
for z in range(d):
    v=lit(16,16,z); cls.append([v if pat[z]=="1" else -v])
if len(sys.argv)>4 and sys.argv[4]=='sb':
  for r in range(k): cls.append([-gv(r,0,0)])
  for s in range(1,k): cls.append([-gv(0,s,0)])
  def lex_le(A,B):
    eq=None
    for a,b in zip(A,B):
        if eq is None:
            cls.append([-a,b]); e=new(); cls.extend([[-e,-a,b],[-e,a,-b],[e,a,b],[e,-a,-b]]); eq=e
        else:
            cls.append([-eq,-a,b]); e=new(); cls.extend([[-e,eq],[-e,-a,b],[-e,a,-b],[e,-eq,a,b],[e,-eq,-a,-b]]); eq=e
  row=lambda r: [gv(r,s,z) for s in range(k) for z in range(d)]
  col=lambda s: [gv(r,s,z) for r in range(k) for z in range(d)]
  for r in range(1,k-1): lex_le(row(r),row(r+1))
  for s in range(1,k-1): lex_le(col(s),col(s+1))
S=Cadical153(bootstrap_with=cls)
t=time.time(); r=S.solve(); print('d',d,pat,sys.argv[4:] ,'SAT' if r else 'UNSAT',len(cls),'clauses',f'{time.time()-t:.1f}s',flush=True)
