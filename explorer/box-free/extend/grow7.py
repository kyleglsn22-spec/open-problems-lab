import sys,random,itertools,numpy as np,time
import os; H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,os.path.join(H,'..','doubling')); sys.path.insert(0,H)
from affine import PAT, double
from cube_ext import ext_cube
from pysat.solvers import Cadical153
k=int(os.environ.get("K","7")); var=lambda x,y,z: x*k*k+y*k+z+1
s=Cadical153(); P=list(itertools.combinations(range(k),2)); seen=set()
for xs in P:
  for ys in P:
    for zs in P:
      L=[var(x,y,z) for x in xs for y in ys for z in zs]
      for pat in PAT:
        cl=tuple(sorted((-l if p else l) for l,p in zip(L,pat)))
        if cl not in seen: seen.add(cl); s.add_clause(list(cl))
random.seed(int(sys.argv[1]))
A=tuple(int(a) for a in sys.argv[2].split(','))
for it in range(int(sys.argv[3])):
    ass=[random.choice((1,-1))*v for v in random.sample(range(1,k**3+1),12)]
    if not s.solve(assumptions=ass): continue
    m=s.get_model()
    f=[[[int(m[var(x,y,z)-1]>0) for z in range(k)] for y in range(k)] for x in range(k)]
    c=np.array(double(f)); t=time.time()
    r=ext_cube(c,A)
    if r[0]: open(f"ext_{sys.argv[1]}_{it}_{sys.argv[2].replace(',','-')}.txt","w").write("".join(map(str,r[4].flatten())))
    print(it,A,r[:3],f'{time.time()-t:.0f}s',flush=True)
