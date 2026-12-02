import sys, itertools, time, json, random
from pysat.solvers import Solver
src=sys.argv[1]; trials=int(sys.argv[2])
s=''.join(ch for ch in open(src).read() if ch in '01')
C=[[[int(s[(x*16+y)*16+z]) for z in range(16)] for y in range(16)] for x in range(16)]
def perm_axes(C,ax):  # make axis ax the z axis
  idx=lambda x,y,z:(x,y,z)
  if ax==2: return C
  if ax==1: return [[[C[x][z][y] for z in range(16)] for y in range(16)] for x in range(16)]
  return [[[C[z][y][x] for z in range(16)] for y in range(16)] for x in range(16)]
def test(Cz,layers):
  m=len(layers); v=lambda x,y,z:(x*17+y)*m+z+1; cl=[]
  for X in itertools.combinations(range(17),2):
    for Y in itertools.combinations(range(17),2):
      for Z in itertools.combinations(range(m),2):
        q=[v(x,y,z) for x in X for y in Y for z in Z]; cl+=[q,[-u for u in q]]
  for x in range(16):
    for y in range(16):
      for i,z in enumerate(layers): cl.append([v(x,y,i) if Cz[x][y][z] else -v(x,y,i)])
  S=Solver(name='cadical195',bootstrap_with=cl); r=S.solve(); S.delete(); return r
random.seed(1); best=0
for ax in range(3):
  Cz=perm_axes(C,ax)
  for m in range(5,10):
    ok=any(test(Cz,sorted(random.sample(range(16),m))) for _ in range(trials))
    print(src.split('/')[-1],'axis',ax,'m',m,'SAT' if ok else 'none found',flush=True)
    if not ok: break
