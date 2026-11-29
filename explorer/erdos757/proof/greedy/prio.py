import os
import sys, random, glob
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),"..","..","cell25"))
from engine import parse_canon
from greedy_mc import greedy
def score(n,E,shift,T=1500,seed=2):
    rng=random.Random(seed); deg=[0]*n
    for e in E:
        for v in e: deg[v]+=1
    s=0
    for _ in range(T):
        key=[rng.random()+shift[deg[v]] for v in range(n)]
        o=sorted(range(n),key=lambda v:key[v]); s+=greedy(n,E,o)
    return 9*s/T/(12*n-3*len(E))
reps=[]
for f in sorted(glob.glob(os.path.join(os.path.dirname(os.path.abspath(__file__)),"out","cells")+"/cell_*_D3.txt")):
    rs=[parse_canon(l[2:]) for l in open(f) if l.startswith("C ")]
    reps+=rs[:40]
random.Random(0).shuffle(reps); reps=reps[:250]
for sh in [(0,0,0,0),(0,0.2,0.1,0),(0,-0.2,-0.1,0),(0,0,0.1,0.2),(0,0,-0.1,-0.2),(0,0.3,0,0),(0,-0.3,0,0),(0,0,0,0.3),(0,0,0,-0.3)]:
    vals=[score(n,E,sh) for n,E in reps]
    print(sh,"min %.4f"%min(vals),"mean %.4f"%(sum(vals)/len(vals)))
