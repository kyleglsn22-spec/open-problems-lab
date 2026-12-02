import sys, itertools, time, numpy as np
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
k=int(sys.argv[1]); T=int(sys.argv[2]); seed_core=len(sys.argv)>3 and sys.argv[3]=='core'
pool=IDPool(); a=lambda t,x,y: pool.id(('a',t,x,y)); e=lambda x,y: pool.id(('e',x,y))
cl=[]
for t,u in itertools.combinations(range(3),2):
  for x1,x2 in itertools.combinations(range(k),2):
    for y1,y2 in itertools.combinations(range(k),2):
      lits=[a(s,x,y) for s in (t,u) for x in (x1,x2) for y in (y1,y2)]
      cl.append([-l for l in lits]); cl.append(lits)
for x in range(k):
  for y in range(k):
    # e -> all equal
    for s,r in ((0,1),(1,2)):
      cl.append([-e(x,y),-a(s,x,y),a(r,x,y)]); cl.append([-e(x,y),a(s,x,y),-a(r,x,y)])
card=CardEnc.atleast([e(x,y) for x in range(k) for y in range(k)],bound=T,vpool=pool,encoding=EncType.seqcounter)
cl+=card.clauses
assum=[]
if seed_core:
  s=''.join(ch for ch in open('/home/user/lab/explorer/box-free/cube16.txt').read() if ch in '01')
  c=np.array([int(v) for v in s]).reshape(16,16,16)
  best=max(itertools.combinations(range(16),3),key=lambda tr:((c[:,:,tr[0]]==c[:,:,tr[1]])&(c[:,:,tr[1]]==c[:,:,tr[2]])).sum())
  for t,z in enumerate(best):
    for x in range(16):
      for y in range(16): assum.append(a(t,x,y) if c[x,y,z] else -a(t,x,y))
S=Cadical153(bootstrap_with=cl); t0=time.time(); r=S.solve(assumptions=assum)
out='SAT' if r else 'UNSAT'
if r:
  m=set(l for l in S.get_model() if l>0)
  A=np.array([[[1 if a(t,x,y) in m else 0 for y in range(k)] for x in range(k)] for t in range(3)])
  N=int(((A[0]==A[1])&(A[1]==A[2])).sum())
  # verify
  bad=0
  for t,u in itertools.combinations(range(3),2):
    for x1,x2 in itertools.combinations(range(k),2):
      for y1,y2 in itertools.combinations(range(k),2):
        v={A[s][x][y] for s in (t,u) for x in (x1,x2) for y in (y1,y2)}
        bad+= len(v)==1
  np.save(f'tri_k{k}_T{T}.npy',A); out+=f' N={N} boxes={bad}'
print(k,T,'core' if seed_core else 'free',out,f'{time.time()-t0:.1f}s',flush=True)
