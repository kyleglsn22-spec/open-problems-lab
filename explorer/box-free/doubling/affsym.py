# affine-box-free k-cube with diagonal cyclic symmetry f(x+s,y+s,z+s)=f(x,y,z)^tf (mod k) and optional rotation
import sys, itertools
from affine import solve, double, boxfree
k=int(sys.argv[1]); s=int(sys.argv[2]); tf=int(sys.argv[3]); rot=int(sys.argv[4])
N=k**3; idx=lambda x,y,z:(x*k+y)*k+z
par=list(range(N)); sg=[0]*N
def find(a):
    p=0
    while par[a]!=a: p^=sg[a]; a=par[a]
    return a,p
gens=[lambda x,y,z:(((x+s)%k,(y+s)%k,(z+s)%k),tf)]
if rot: gens.append(lambda x,y,z:((y,z,x),0))
bad=False
for x in range(k):
  for y in range(k):
    for z in range(k):
      for g in gens:
        (a2,b2,c2),fl=g(x,y,z); ra,pa=find(idx(x,y,z)); rb,pb=find(idx(a2,b2,c2))
        if ra==rb:
            if pa^pb!=fl: bad=True
        else: par[ra]=rb; sg[ra]=pa^pb^fl
if bad: print("INCONSISTENT"); sys.exit()
roots={}
def lit(x,y,z):
    r,p=find(idx(x,y,z))
    if r not in roots: roots[r]=len(roots)+1
    return -roots[r] if p else roots[r]
f,ncl,t=solve(k,sym=lit)
print(sys.argv[1:],"vars",len(roots),"SAT" if f else "UNSAT","%.1fs"%t,flush=True)
if f:
    print("doubled boxfree", boxfree(double(f)))
    import json; json.dump({"k":k,"spec":sys.argv[1:],"f":["".join(str(v) for row in pl for v in row) for pl in f]},open(f"affsym{k}_{s}_{tf}_{rot}.json","w"))
