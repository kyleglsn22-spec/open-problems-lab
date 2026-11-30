# Three columns i,j,l of a box-free k-cube restricted to the k x k grid of (layer x, row y).
# a,b,c in {0,1}^{k x k}. Slot (pair, colour) marks cells where the pair agrees in that colour; box-free => each
# slot is C4-free (no two layers x two rows all marked). Ask: can #constant cells (000 or 111) be >= T?
import sys, itertools, time
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
k=int(sys.argv[1]); T=int(sys.argv[2]); solver=sys.argv[3] if len(sys.argv)>3 else 'cadical195'
lexb = '--lex' in sys.argv
V=lambda t,x,y: t*k*k+x*k+y+1   # t=0,1,2 for a,b,c
top=[3*k*k]; cls=[]
def new(): top[0]+=1; return top[0]
P=list(itertools.combinations(range(k),2))
for (t,u) in [(0,1),(0,2),(1,2)]:
  for col in (0,1):
    sg = 1 if col==0 else -1   # colour 0 marked when both false: clause needs some literal true -> (a or b) for colour 0
    for (x1,x2) in P:
      for (y1,y2) in P:
        cls.append([sg*V(w,x,y) for w in (t,u) for x in (x1,x2) for y in (y1,y2)])
E=[]
for x in range(k):
  for y in range(k):
    for sg in (1,-1):
      e=new(); E.append(e)
      for t in range(3): cls.append([-e, -sg*V(t,x,y)])  # e -> all equal to colour (sg=1: all false)
enc=CardEnc.atleast(E,T,top_id=top[0],encoding=EncType.seqcounter); top[0]=max(top[0],enc.nv); cls+=enc.clauses
print('k',k,'T',T,'vars',top[0],'clauses',len(cls),flush=True)
s=Solver(name=solver,bootstrap_with=cls); t0=time.time(); r=s.solve()
print('result','SAT' if r else 'UNSAT','%.1fs'%(time.time()-t0),flush=True)
if r:
  m=set(u for u in s.get_model() if u>0)
  g=[[''.join(str(int(V(t,x,y) in m)) for t in range(3)) for y in range(k)] for x in range(k)]
  nc=sum(1 for row in g for v in row if v in('000','111')); print('const',nc)
