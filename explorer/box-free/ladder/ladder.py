# Is there a box-free a x b x m 2-colouring? (no monochromatic 2x2x2 combinatorial box). Plain SAT, one symmetry fix.
import sys, itertools, time, json
from pysat.solvers import Solver
a,b,m=map(int,sys.argv[1:4]); solver=sys.argv[4] if len(sys.argv)>4 else 'cadical195'
v=lambda x,y,z: (x*b+y)*m+z+1
cl=[]
for X in itertools.combinations(range(a),2):
  for Y in itertools.combinations(range(b),2):
    for Z in itertools.combinations(range(m),2):
      c=[v(x,y,z) for x in X for y in Y for z in Z]; cl+=[c,[-u for u in c]]
cl.append([v(0,0,0)])  # colour swap symmetry
s=Solver(name=solver,bootstrap_with=cl); t=time.time(); r=s.solve(); dt=round(time.time()-t,1)
rec={'a':a,'b':b,'m':m,'solver':solver,'result':'SAT' if r else 'UNSAT','secs':dt}
if r:
  mod=set(l for l in s.get_model() if l>0)
  rec['colouring']=''.join('1' if v(x,y,z) in mod else '0' for x in range(a) for y in range(b) for z in range(m))
print(json.dumps(rec),flush=True)
