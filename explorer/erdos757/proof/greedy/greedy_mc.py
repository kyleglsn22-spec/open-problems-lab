import os
import sys, random, glob, re
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),"..","..","cell25"))
from engine import parse_canon
def greedy(n,E,order):
    inc=[False]*n; byv=[[] for _ in range(n)]
    for e in E:
        for v in e: byv[v].append(e)
    for v in order:
        ok=True
        for e in byv[v]:
            o=[u for u in e if u!=v]
            if inc[o[0]] and inc[o[1]]: ok=False;break
        inc[v]=ok
    return sum(inc)
def mc(n,E,T=4000,rng=random.Random(1)):
    o=list(range(n)); s=0
    for _ in range(T):
        rng.shuffle(o); s+=greedy(n,E,o)
    return s/T
if __name__=="__main__":
 for f in sys.argv[1:]:
     k=re.findall(r'\d+',f.split('/')[-1]); n,m,t=map(int,k[:3])
     reps=[parse_canon(l[2:]) for l in open(f) if l.startswith("C ")]
     if not reps: continue
     vals=[mc(*r) for r in reps]
     print(f.split('/')[-1], "alpha",n-t,"greedy min %.3f max %.3f"%(min(vals),max(vals)), "dens %.3f"%(min(vals)/n), "need",n-t)
