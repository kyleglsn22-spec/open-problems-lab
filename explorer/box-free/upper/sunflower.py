# Colour-1 side fixed: G, sG, s^2G with s a 3-cycle on three concurrent lines (rows). Ask: can the rest be covered by
# three C4-free colour-0 slots sharing a common core T' with |T'| >= T0 ?
import sys, itertools, time
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
T0=int(sys.argv[1]); mode=sys.argv[2] if len(sys.argv)>2 else 'conc'
import os
Q=int(os.environ.get('Q','4'))
if Q==4: add=lambda a,b:a^b; mul=lambda a,b:[[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]][a][b]
else: add=lambda a,b:(a+b)%Q; mul=lambda a,b:(a*b)%Q
k=Q*Q+Q; ZK=Q**3+2*Q*Q
pts=set()
for v in itertools.product(range(Q),repeat=3):
  if v==(0,0,0): continue
  f=next(x for x in v if x); inv=next(i for i in range(1,Q) if mul(f,i)==1)
  pts.add(tuple(mul(inv,x) for x in v))
pts=sorted(pts)
def dot(p,l):
  s=0
  for a,b in zip(p,l): s=add(s,mul(a,b))
  return s
P0=(1,0,0); L0=(0,1,0)
Pt=[p for p in pts if p!=P0]; Ln=[l for l in pts if l!=L0]
G=[[int(dot(Pt[y],Ln[x])==0) for y in range(k)] for x in range(k)]   # rows=lines x, cols=points y
assert sum(map(sum,G))==ZK
# choose three rows (lines) of degree 5 through a common column (point)
deg=[sum(r) for r in G]
best=None
for c in range(k):
  rows=[x for x in range(k) if G[x][c] and deg[x]==Q+1]
  if len(rows)>=3: best=(c,rows[:3]); break
c,(r1,r2,r3)=best
perm={r1:r2,r2:r3,r3:r1}
def img(M,p):  # row permutation image: new row p[x] gets old row x
  N=[row[:] for row in M]
  for x,y in p.items(): N[y]=M[x][:]
  return N
E=[G, img(G,perm), img(G,{v:kk for kk,v in perm.items()})]
K=[[E[0][x][y]&E[1][x][y]&E[2][x][y] for y in range(k)] for x in range(k)]
for i,j in [(0,1),(0,2),(1,2)]:
  assert all((E[i][x][y]&E[j][x][y])==K[x][y] for x in range(k) for y in range(k)), 'not a sunflower'
R1=[[E[0][x][y]|E[1][x][y]|E[2][x][y] for y in range(k)] for x in range(k)]
print('K',sum(map(sum,K)),'R1',sum(map(sum,R1)))
cells=[(x,y) for x in range(k) for y in range(k) if not R1[x][y]]
pool=IDPool(); cls=[]
# class vars: p[a](cell) petal of slot a, t(cell) core
pv=lambda a,x,y: pool.id(('p',a,x,y)); tv=lambda x,y: pool.id(('t',x,y))
inF=lambda a,x,y: pool.id(('f',a,x,y))
for (x,y) in cells:
  lits=[pv(0,x,y),pv(1,x,y),pv(2,x,y),tv(x,y)]
  cls+=CardEnc.equals(lits,1,vpool=pool).clauses
  for a in range(3):
    f=inF(a,x,y); cls+=[[-f,pv(a,x,y),tv(x,y)],[f,-pv(a,x,y)],[f,-tv(x,y)]]
R0=set(cells)
PR=list(itertools.combinations(range(k),2))
for a in range(3):
  for (x1,x2) in PR:
    for (y1,y2) in PR:
      q=[(x1,y1),(x1,y2),(x2,y1),(x2,y2)]
      if all(c in R0 for c in q): cls.append([-inF(a,*c) for c in q])
cls+=CardEnc.atleast([tv(x,y) for (x,y) in cells],T0,vpool=pool).clauses
s=Solver(name='cadical195',bootstrap_with=cls); t=time.time(); r=s.solve()
print('T0',T0,'SAT' if r else 'UNSAT',round(time.time()-t,1),'=> N would be',sum(map(sum,K))+T0)
if r:
  m=set(l for l in s.get_model() if l>0)
  print('F sizes',[sum(1 for (x,y) in cells if inF(a,x,y) in m) for a in range(3)])
