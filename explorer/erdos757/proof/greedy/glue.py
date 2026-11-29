import os
import sys, random, glob
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),"..","..","cell25"))
from engine import parse_canon
from greedy_mc import mc
from bsearch import sparse_ok, has_f7, linear_ok
worst=[]
for f in sorted(glob.glob(os.path.join(os.path.dirname(os.path.abspath(__file__)),"out","cells")+"/cell_*_D3.txt")):
    for n,E in [parse_canon(l[2:]) for l in open(f) if l.startswith("C ")][:200]:
        w=12*n-3*len(E)
        if 12*n-3*len(E)>0: worst.append((9*mc(n,E,400)/w,n,E))
worst.sort(); worst=worst[:12]
rng=random.Random(5); res=[]
def deg(n,E):
    d=[0]*n
    for e in E:
        for v in e: d[v]+=1
    return d
for _ in range(300):
    (_,n1,E1),(_,n2,E2)=rng.choice(worst),rng.choice(worst)
    E=list(E1)+[tuple(v+n1 for v in e) for e in E2]; n=n1+n2
    d=deg(n,E)
    mode=rng.random()
    a=[v for v in range(n1) if d[v]<=2]; b=[v for v in range(n1,n) if d[v]<=2]
    if mode<0.5:
        E.append((rng.choice(a),rng.choice(b),n)); n+=1
    else:
        # two connecting edges sharing nothing, each with a fresh vertex... or edge x,y1,y2
        x=rng.choice(a); y1,y2=rng.sample(b,2); E.append(tuple(sorted((x,y1,y2))))
    d=deg(n,E)
    if max(d)>3 or not linear_ok(E) or len(E)>n-2 or has_f7(n,E) or not sparse_ok(n,E): continue
    res.append((9*mc(n,E,1500)/(12*n-3*len(E)),n,len(E)))
res.sort(); print(res[:8]); print("worst singles",[round(w[0],4) for w in worst[:5]])
