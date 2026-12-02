import sys, itertools, random, time, json, multiprocessing as mp
from pysat.solvers import Cadical153
n=int(sys.argv[1]); trials=int(sys.argv[2]); cap=float(sys.argv[3])
v=lambda x,y,z: (x*n+y)*n+z+1
P=list(itertools.combinations(range(n),2)); CL=[]
for (x1,x2) in P:
  for (y1,y2) in P:
    for (z1,z2) in P:
      L=[v(x,y,z) for x in (x1,x2) for y in (y1,y2) for z in (z1,z2)]
      CL.append(L); CL.append([-l for l in L])
cells=list(range(1,n**3+1))
def test(args):
  frac,seed=args
  r=random.Random(seed); k=int(frac*n**3)
  ass=[c if r.random()<0.5 else -c for c in r.sample(cells,k)]
  s=Cadical153(bootstrap_with=CL); return s.solve(assumptions=ass)
def rate(frac):
  ok=0; to=0
  with mp.Pool(2) as pool:
    hs=[pool.apply_async(test,((frac,1000*int(frac*1e4)+t),)) for t in range(trials)]
    for h in hs:
      try: ok+=bool(h.get(cap))
      except mp.TimeoutError: to+=1
    pool.terminate()
  return ok,to
lo,hi=0.0,1.0
res={}
for it in range(8):
  mid=(lo+hi)/2; ok,to=rate(mid); res[round(mid,4)]=(ok,to)
  if ok*2>=trials: lo=mid
  else: hi=mid
print(json.dumps({'n':n,'cells':n**3,'half_point_frac':round((lo+hi)/2,4),'half_point_cells':int((lo+hi)/2*n**3),'trials':trials,'detail':res}),flush=True)
