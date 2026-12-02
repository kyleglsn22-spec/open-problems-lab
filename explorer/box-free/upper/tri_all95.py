# Case II: all six slots of a 20x20x3 triple have exactly 95 ones (=> N=85). SAT or UNSAT?
import sys, itertools, time
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
k=int(sys.argv[1]); Z=int(sys.argv[2])
V=lambda t,x,y: t*k*k+x*k+y+1
top=[3*k*k]; cls=[]
def new(): top[0]+=1; return top[0]
PR=list(itertools.combinations(range(k),2))
for (t,u) in [(0,1),(0,2),(1,2)]:
  for sg in (1,-1):
    for (x1,x2) in PR:
      for (y1,y2) in PR:
        cls.append([sg*V(w,x,y) for w in (t,u) for x in (x1,x2) for y in (y1,y2)])
    sl=[]
    for x in range(k):
      for y in range(k):
        z=new(); sl.append(z); a,b=sg*V(t,x,y),sg*V(u,x,y)
        cls.extend([[-z,a],[-z,b],[z,-a,-b]])
    e=CardEnc.equals(sl,Z,top_id=top[0],encoding=EncType.totalizer); top[0]=max(top[0],e.nv); cls.extend(e.clauses)
# symmetry: cell (0,0) constant 1 is WLOG? not safe; only fix colour of slice0 cell(0,0)=1 (complement symmetry)
cls.append([V(0,0,0)])
print('k',k,'Z',Z,'vars',top[0],'clauses',len(cls),flush=True)
s=Solver(name='cadical195',bootstrap_with=cls); t0=time.time(); r=s.solve()
print('k',k,'Z',Z,'result','SAT' if r else 'UNSAT','%.1fs'%(time.time()-t0),flush=True)
