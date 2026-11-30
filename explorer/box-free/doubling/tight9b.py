# k=9 with constraints forced by the counting argument (equality case):
# in every slice (any axis), any two rows differ in 4 or 5 places (and any two columns).
# --exact: every rectangle has exactly one layer in each even class (also implied by equality).
# norm: f = 0 on the three axis lines (adding a(x)+b(y)+c(z) keeps affine-box-freeness, so this is WLOG).
# Superseded: counting.md proves k = 9 impossible by hand. Usage: python3 tight9b.py norm cadical195 [--exact]
import itertools, time, sys
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from affine import PAT, double, boxfree
k=9; var=lambda x,y,z: x*k*k+y*k+z+1
top=[k**3]
def new(): top[0]+=1; return top[0]
cls=[]
P=list(itertools.combinations(range(k),2))
for (x1,x2) in P:
  for (y1,y2) in P:
    for (z1,z2) in P:
      L=[var(x,y,z) for x in (x1,x2) for y in (y1,y2) for z in (z1,z2)]
      for pat in PAT: cls.append([(-l if p else l) for l,p in zip(L,pat)])
norm = len(sys.argv)>1 and sys.argv[1]=='norm'
if norm:
  for t in range(k): cls += [[-var(t,0,0)],[-var(0,t,0)],[-var(0,0,t)]]
def xor(a,b):
  e=new(); cls.extend([[-e,a,b],[-e,-a,-b],[e,-a,b],[e,a,-b]]); return e
cell=[lambda s,i,j:var(s,i,j), lambda s,i,j:var(i,s,j), lambda s,i,j:var(i,j,s)]
nc=0
for c in cell:
  for s in range(k):
    for tr in (False,True):
      for (i1,i2) in P:
        D=[xor(c(s,i1,j),c(s,i2,j)) if not tr else xor(c(s,j,i1),c(s,j,i2)) for j in range(k)]
        for enc in (CardEnc.atleast(D,4,top_id=top[0],encoding=EncType.seqcounter), ):
          top[0]=max(top[0],enc.nv); cls.extend(enc.clauses)
        enc=CardEnc.atmost(D,5,top_id=top[0],encoding=EncType.seqcounter); top[0]=max(top[0],enc.nv); cls.extend(enc.clauses); nc+=1

exact = '--exact' in sys.argv
if exact:
  from pysat.card import CardEnc as CE
  ne=0
  for c in cell:
    for (i1,i2) in P:
      for (j1,j2) in P:
        E={0:[],1:[],2:[],3:[]}
        for s_ in range(k):
          a,b,cc,d=c(s_,i1,j1),c(s_,i1,j2),c(s_,i2,j1),c(s_,i2,j2)
          e1,e2,e3=xor(a,b),xor(a,cc),xor(a,d)
          for cl,(u,v) in enumerate([(0,0),(0,1),(1,0),(1,1)]):
            w=u^v; ind=new()
            lits=[(e1 if u else -e1),(e2 if v else -e2),(e3 if w else -e3)]
            for l in lits: cls.append([-ind,l])
            cls.append([ind]+[-l for l in lits])
            E[cl].append(ind)
        for cl in range(4):
          enc=CE.equals(E[cl],1,top_id=top[0],encoding=EncType.seqcounter); top[0]=max(top[0],enc.nv); cls.extend(enc.clauses); ne+=1
  print('exact-one constraints',ne,flush=True)
print('card constraints',nc,'clauses',len(cls),flush=True)
s=Solver(name=[a for a in sys.argv[2:] if not a.startswith('--')][0], bootstrap_with=cls); t=time.time(); r=s.solve()
print('result', 'SAT' if r else 'UNSAT', '%.1fs'%(time.time()-t), flush=True)
if r:
  m=set(u for u in s.get_model() if u>0); f=[[[int(var(x,y,z) in m) for z in range(k)] for y in range(k)] for x in range(k)]
  print('doubled boxfree', boxfree(double(f))); print(f)
