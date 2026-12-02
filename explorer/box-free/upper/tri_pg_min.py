# Triple of slices (a,b,c) on 20x20; colour-1 slot of (a,b) FIXED to PG(2,4) minus an incident point-line pair
# (by Damasdi-Heger-Szonyi Cor 3.19 (3.3), every extremal (q^3+2q^2)-edge C4-free (q^2+q)x(q^2+q) config is this, up to row/col permutation).
# Ask: can #constant cells N >= T ?
import sys, itertools, time
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
T=int(sys.argv[1])
Q=int(__import__('os').environ.get('Q','4'))
if Q==4:
  add=lambda a,b:a^b; mul=lambda a,b:[[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]][a][b]
else:
  add=lambda a,b:(a+b)%Q; mul=lambda a,b:(a*b)%Q
k=Q*Q+Q
pts=set()
for v in itertools.product(range(Q),repeat=3):
  if v==(0,0,0): continue
  f=next(x for x in v if x); inv=next(i for i in range(1,Q) if mul(f,i)==1)
  pts.add(tuple(mul(inv,x) for x in v))
pts=sorted(pts); assert len(pts)==Q*Q+Q+1
def dot(p,l):
  s=0
  for a,b in zip(p,l): s=add(s,mul(a,b))
  return s
lines=pts[:]
P0=(1,0,0); L0=(0,1,0)
P=[p for p in pts if p!=P0]; L=[l for l in lines if l!=L0]
Einc=[[int(dot(P[x],L[y])==0) for y in range(k)] for x in range(k)]
ZK=Q**3+2*Q*Q; assert sum(map(sum,Einc))==ZK
V=lambda t,x,y: t*k*k+x*k+y+1
top=[3*k*k]; cls=[]
def new(): top[0]+=1; return top[0]
PR=list(itertools.combinations(range(k),2))
for (t,u) in [(0,1),(0,2),(1,2)]:
  for sg in (1,-1):
    if (t,u)==(0,1) and sg==-1: continue  # fixed slot, C4-free by construction
    for (x1,x2) in PR:
      for (y1,y2) in PR:
        cls.append([sg*V(w,x,y) for w in (t,u) for x in (x1,x2) for y in (y1,y2)])
for x in range(k):
  for y in range(k):
    if Einc[x][y]: cls+= [[V(0,x,y)],[V(1,x,y)]]
    else: cls.append([-V(0,x,y),-V(1,x,y)])

# N=88 strengthening: every slot is extremal => exactly 96 ones, row/col degrees in {4,5}
STRONG='--strong' in sys.argv
if STRONG:
  for (t,u) in [(0,1),(0,2),(1,2)]:
    for sg in (1,-1):
      if (t,u)==(0,1) and sg==1: continue
      sl=[]
      for x in range(k):
        for y in range(k):
          z=new(); sl.append(z)
          a,b=sg*V(t,x,y),sg*V(u,x,y)  # sg=1: colour1 -> both true ; sg=-1: colour0 -> both false
          cls.extend([[-z,a],[-z,b],[z,-a,-b]])
      def card(lits,lo,hi):
        for e in (CardEnc.atleast(lits,lo,top_id=top[0],encoding=EncType.seqcounter),):
          top[0]=max(top[0],e.nv); cls.extend(e.clauses)
        e=CardEnc.atmost(lits,hi,top_id=top[0],encoding=EncType.seqcounter); top[0]=max(top[0],e.nv); cls.extend(e.clauses)
      card(sl,ZK,ZK)
      # degree-4 indicator per row/col; two rows (cols) with no common mark must both have degree 4
      def dvars(lines):
        ds=[]
        for ln in lines:
          d=new(); ds.append(d)
          # d <-> sum(ln)<=4 ; we only need (sum<=4 -> d) i.e. (not d -> sum>=5)
          e=CardEnc.atleast(ln,Q+1,top_id=top[0],encoding=EncType.seqcounter); top[0]=max(top[0],e.nv)
          for c in e.clauses: cls.append(c+[d])
          # d -> sum<=4
          e=CardEnc.atmost(ln,Q,top_id=top[0],encoding=EncType.seqcounter); top[0]=max(top[0],e.nv)
          for c in e.clauses: cls.append(c+[-d])
        return ds
      R=[sl[x*k:(x+1)*k] for x in range(k)]; C=[sl[y::k] for y in range(k)]
      for lines in (R,C):
        ds=dvars(lines)
        cls.append([]) if False else None
        e=CardEnc.equals(ds,Q,top_id=top[0],encoding=EncType.seqcounter); top[0]=max(top[0],e.nv); cls.extend(e.clauses)
        for i1,i2 in PR:
          aux=[]
          for y in range(k):
            w=new(); aux.append(w); cls.extend([[-w,lines[i1][y]],[-w,lines[i2][y]]])
          cls.append(aux+[ds[i1]]); cls.append(aux+[ds[i2]])
      for x in range(k): card(sl[x*k:(x+1)*k],Q,Q+1)
      for y in range(k): card(sl[y::k],Q,Q+1)
# Case I strengthening (idea seat R1): total >= 570 => other five slots each >= 90 ones
MIN=int(__import__('os').environ.get('MINSLOT','90'))
for (t,u) in [(0,1),(0,2),(1,2)]:
  for sg in (1,-1):
    if (t,u)==(0,1) and sg==1: continue
    sl=[]
    for x in range(k):
      for y in range(k):
        z=new(); sl.append(z)
        a,b=sg*V(t,x,y),sg*V(u,x,y)
        cls.extend([[-z,a],[-z,b],[z,-a,-b]])
    e=CardEnc.atleast(sl,MIN,top_id=top[0],encoding=EncType.totalizer); top[0]=max(top[0],e.nv); cls.extend(e.clauses)
E=[]
for x in range(k):
  for y in range(k):
    for sg in (1,-1):
      e=new(); E.append(e)
      for t in range(3): cls.append([-e,-sg*V(t,x,y)])
enc=CardEnc.atleast(E,T,top_id=top[0],encoding=EncType.seqcounter); top[0]=max(top[0],enc.nv); cls+=enc.clauses
print('T',T,'vars',top[0],'clauses',len(cls),flush=True)
s=Solver(name=__import__('os').environ.get('SOLVER','cadical195'),bootstrap_with=cls); t0=time.time(); r=s.solve()
print('T',T,'result','SAT' if r else 'UNSAT','%.1fs'%(time.time()-t0),flush=True)
if r:
  m=set(u for u in s.get_model() if u>0)
  g=[[''.join(str(int(V(t,x,y) in m)) for t in range(3)) for y in range(k)] for x in range(k)]
  print('const',sum(v in('000','111') for row in g for v in row))
  for row in g: print(' '.join(row))
