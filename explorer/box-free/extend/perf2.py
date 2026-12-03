import sys,random,itertools,numpy as np
import os; H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,os.path.join(H,'..','doubling'))
from affine import PAT, double
from pysat.solvers import Cadical153
exec(open(os.path.join(H,'perf.py')).read().split("res=[]")[0].replace("c=np.array","c0=np.array"))
k=8; var=lambda x,y,z: x*k*k+y*k+z+1
s=Cadical153(); P=list(itertools.combinations(range(k),2)); seen=set()
for xs in P:
  for ys in P:
    for zs in P:
      L=[var(x,y,z) for x in xs for y in ys for z in zs]
      for pat in PAT:
        cl=tuple(sorted((-l if p else l) for l,p in zip(L,pat)))
        if cl not in seen: seen.add(cl); s.add_clause(list(cl))
random.seed(7); tot=0; sat=0
for it in range(int(sys.argv[2])):
    ass=[random.choice((1,-1))*v for v in random.sample(range(1,k**3+1),12)]
    if not s.solve(assumptions=ass): continue
    m=s.get_model()
    f=[[[int(m[var(x,y,z)-1]>0) for z in range(k)] for y in range(k)] for x in range(k)]
    c=np.array(double(f))
    for Z in random.sample(list(itertools.combinations(range(8),d)),5):
        r=test(list(Z),random.randint(0,1)); tot+=1; sat+=r
print('d',d,'random blocks',sys.argv[2],'tests',tot,'SAT',sat)
