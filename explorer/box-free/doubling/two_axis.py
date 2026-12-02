# two-axis doubling probe, encoding with helper variables
# f on [k]x[k]x[m]; forbidden: two layers z1<z2 and a rectangle R with f(.,.,z1)|R == f(.,.,z2)|R of even weight
import sys, time, itertools, json, threading
from pysat.solvers import Cadical153
k=int(sys.argv[1]); m=int(sys.argv[2]); cap=int(sys.argv[3]); sh=int(sys.argv[4]) if len(sys.argv)>4 else 0
nv=[0]
def new():
    nv[0]+=1; return nv[0]
F=[[[0]*m for y in range(k)] for x in range(k)]
for z in range(m):
    for x in range(k):
        for y in range(k):
            if F[x][y][z]==0:
                v=new(); a,b=x,y
                while F[a][b][z]==0:
                    F[a][b][z]=v
                    if sh==0: break
                    a=(a+sh)%k; b=(b+sh)%k
s=Cadical153()
def xor2(a,b):
    d=new()
    s.add_clause([-d,a,b]); s.add_clause([-d,-a,-b]); s.add_clause([d,-a,b]); s.add_clause([d,a,-b]); return d
# row-pair xor inside a layer: e[z][y1][y2][x]... parity of rectangle = xor of 4 cells
RX={}  # (z,x1,x2,y) -> xor of f(x1,y,z), f(x2,y,z)
for z in range(m):
    for x1,x2 in itertools.combinations(range(k),2):
        for y in range(k):
            RX[z,x1,x2,y]=xor2(F[x1][y][z],F[x2][y][z])
ODD={} # (z,x1,x2,y1,y2) -> rectangle has odd weight
for z in range(m):
    for x1,x2 in itertools.combinations(range(k),2):
        for y1,y2 in itertools.combinations(range(k),2):
            ODD[z,x1,x2,y1,y2]=xor2(RX[z,x1,x2,y1],RX[z,x1,x2,y2])
D={}
for z1,z2 in itertools.combinations(range(m),2):
    for x in range(k):
        for y in range(k):
            D[z1,z2,x,y]=xor2(F[x][y][z1],F[x][y][z2])
for z1,z2 in itertools.combinations(range(m),2):
    for x1,x2 in itertools.combinations(range(k),2):
        for y1,y2 in itertools.combinations(range(k),2):
            s.add_clause([D[z1,z2,x1,y1],D[z1,z2,x1,y2],D[z1,z2,x2,y1],D[z1,z2,x2,y2],ODD[z1,x1,x2,y1,y2]])
if sh==0:
    for x in range(k): s.add_clause([-F[x][0][0]])
    for y in range(k): s.add_clause([-F[0][y][0]])
t=threading.Timer(cap, lambda: s.interrupt()); t.start()
t0=time.time(); r=s.solve_limited(expect_interrupt=True); t.cancel()
out={'k':k,'m':m,'shift':sh,'result':{True:'SAT',False:'UNSAT',None:'TIMEOUT'}[r],'secs':round(time.time()-t0,1)}
if r:
  mod=set(v for v in s.get_model() if v>0)
  f=[[[1 if F[x][y][z] in mod else 0 for z in range(m)] for y in range(k)] for x in range(k)]
  n=2*k
  c=[[[ (f[x%k][y%k][z]+(x>=k)+(y>=k))&1 for z in range(m)] for y in range(n)] for x in range(n)]
  bad=0
  for x1,x2 in itertools.combinations(range(n),2):
    for y1,y2 in itertools.combinations(range(n),2):
      col=[c[x1][y1][z]+c[x1][y2][z]+c[x2][y1][z]+c[x2][y2][z] for z in range(m)]
      if col.count(0)>=2 or col.count(4)>=2: bad+=1
  out['mono_boxes_bruteforce']=bad
  json.dump(f,open(f'two_axis_{k}_{m}_s{sh}.json','w'))
print(json.dumps(out),flush=True)
