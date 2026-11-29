"""Affine-box-free k-cubes: f:[k]^3->F2 with no 2x2x2 combinatorial box on which f is affine (a+b i+c j+d l).
Doubling: c(x,y,z)=f(x%k,y%k,z%k)^(x>=k)^(y>=k)^(z>=k) is then a box-free 2k-cube."""
import sys, itertools, time
from pysat.solvers import Cadical153
PAT=[]
for a,b,c,d in itertools.product((0,1),repeat=4):
    PAT.append([(a^(b&i)^(c&j)^(d&l)) for i in (0,1) for j in (0,1) for l in (0,1)])
PAT=[[a^(b*i)^(c*j)^(d*l) for i in (0,1) for j in (0,1) for l in (0,1)] for a,b,c,d in itertools.product((0,1),repeat=4)]
def solve(k, sym=None, seed=0, extra=None):
    # sym: function cell->(root cell, parity) via union-find done by caller; here plain vars
    var=lambda x,y,z: x*k*k+y*k+z+1
    lit=lambda x,y,z: var(x,y,z)
    if sym: lit=sym
    s=Cadical153(); P=list(itertools.combinations(range(k),2)); ncl=0; seen=set()
    for (x1,x2) in P:
        for (y1,y2) in P:
            for (z1,z2) in P:
                L=[lit(x,y,z) for x in (x1,x2) for y in (y1,y2) for z in (z1,z2)]
                for pat in PAT:
                    cl=tuple(sorted(set((-l if p else l) for l,p in zip(L,pat))))
                    if any(-u in cl for u in cl): continue
                    if cl in seen: continue
                    seen.add(cl); s.add_clause(list(cl)); ncl+=1
    t=time.time(); r=s.solve()
    if not r: return None, ncl, time.time()-t
    m=set(u for u in s.get_model() if u>0)
    val=lambda l: ((abs(l) in m) ^ (l<0))
    f=[[[int(val(lit(x,y,z))) for z in range(k)] for y in range(k)] for x in range(k)]
    return f, ncl, time.time()-t
def double(f):
    k=len(f); n=2*k
    return [[[f[x%k][y%k][z%k]^(x>=k)^(y>=k)^(z>=k) for z in range(n)] for y in range(n)] for x in range(n)]
def boxfree(c):
    n=len(c); P=list(itertools.combinations(range(n),2))
    for (x1,x2) in P:
        for (y1,y2) in P:
            for (z1,z2) in P:
                s=sum(c[x][y][z] for x in (x1,x2) for y in (y1,y2) for z in (z1,z2))
                if s in (0,8): return False
    return True
if __name__=="__main__":
    k=int(sys.argv[1]); f,ncl,t=solve(k); print("k",k,"clauses",ncl,"secs %.1f"%t,"SAT" if f else "UNSAT",flush=True)
    if f:
        c=double(f); print("doubled boxfree:",boxfree(c))
        import json; json.dump({"k":k,"f":["".join(str(v) for row in pl for v in row) for pl in f]},open(f"aff{k}.json","w"))
