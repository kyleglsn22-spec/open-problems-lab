# tri.py + double-lex symmetry breaking (rows and columns of the k x k grid, each cell a 3-bit pattern)
import sys, itertools, time
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
k=int(sys.argv[1]); T=int(sys.argv[2]); solver=sys.argv[3] if len(sys.argv)>3 else 'cadical195'
V=lambda t,x,y: t*k*k+x*k+y+1
top=[3*k*k]; cls=[]
def new(): top[0]+=1; return top[0]
P=list(itertools.combinations(range(k),2))
for (t,u) in [(0,1),(0,2),(1,2)]:
  for sg in (1,-1):
    for (x1,x2) in P:
      for (y1,y2) in P:
        cls.append([sg*V(w,x,y) for w in (t,u) for x in (x1,x2) for y in (y1,y2)])
E=[]
for x in range(k):
  for y in range(k):
    for sg in (1,-1):
      e=new(); E.append(e)
      for t in range(3): cls.append([-e,-sg*V(t,x,y)])
enc=CardEnc.atleast(E,T,top_id=top[0],encoding=EncType.seqcounter); top[0]=max(top[0],enc.nv); cls+=enc.clauses
def lexle(a,b):  # vector a <=_lex b (a,b lists of vars)
  eq=None
  for i,(p,q) in enumerate(zip(a,b)):
    # if eq so far: p -> q
    pre=[] if eq is None else [-eq]
    cls.append(pre+[-p,q])
    ne=new()
    # ne <-> eq_prev & (p==q)
    cls.append(pre+[p,q,ne]) ; cls.append(pre+[-p,-q,ne])
    cls.append([-ne,-p,q]); cls.append([-ne,p,-q])
    if eq is not None: cls.append([-ne,eq])
    eq=ne
row=lambda x:[V(t,x,y) for y in range(k) for t in range(3)]
col=lambda y:[V(t,x,y) for x in range(k) for t in range(3)]
for x in range(k-1): lexle(row(x),row(x+1))
for y in range(k-1): lexle(col(y),col(y+1))
print('k',k,'T',T,'vars',top[0],'clauses',len(cls),flush=True)
s=Solver(name=solver,bootstrap_with=cls); t0=time.time(); r=s.solve()
print('k',k,'T',T,'result','SAT' if r else 'UNSAT','%.1fs'%(time.time()-t0),flush=True)
