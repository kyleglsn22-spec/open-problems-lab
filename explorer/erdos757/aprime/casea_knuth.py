# Knuth (random-probe) estimate of the number of near-cubic F7/Q8-free linear circuits on n points (3 doors = points 0,1,2).
# Usage: python3 casea_knuth.py n probes seed. Each labelled circuit is generated once (edges added at the lowest
# deficient point in increasing order); unlabelled count ~ labelled / (3! (n-3)!).
import sys,random,math
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from conjb_caseA_anneal import ok
n=int(sys.argv[1]); probes=int(sys.argv[2]); rng=random.Random(int(sys.argv[3]))
target=[2,2,2]+[3]*(n-3)
def probe():
    deg=[0]*n; pairs=set(); E=[]; est=1.0; last=None
    while True:
        def_=[v for v in range(n) if deg[v]<target[v]]
        if not def_: break
        v=def_[0]
        cand=[]
        for i,a in enumerate(def_):
            if a==v or (min(v,a),max(v,a)) in pairs: continue
            for b in def_[i+1:]:
                if b==v or (min(v,b),max(v,b)) in pairs or (a,b) in pairs: continue
                t=tuple(sorted((v,a,b)))
                if last is not None and last[0]==v and t<=last[1]: continue
                cand.append(t)
        if not cand: return 0.0,None
        est*=len(cand); t=rng.choice(cand); E.append(t)
        for x in t: deg[x]+=1
        for p in ((t[0],t[1]),(t[0],t[2]),(t[1],t[2])): pairs.add(p)
        last=(v,t)
    return (est if ok(n,E) else 0.0), E
tot=0.0; good=0; full=0
for i in range(probes):
    e,E=probe()
    if E is not None: full+=1
    if e>0: good+=1
    tot+=e
mean=tot/probes
lab=math.factorial(3)*math.factorial(n-3)
print(n,'probes',probes,'full',full,'valid',good,'labeled est %.3e'%mean,'unlabeled est %.3e'%(mean/lab))
