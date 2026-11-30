import os
import sys, random, glob
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),"..","..","cell25"))
from engine import parse_canon
def a2(n,E,rng):
    t=[rng.random() for _ in range(n)]; s=[rng.random() for _ in range(n)]
    byv=[[tuple(u for u in e if u!=v) for e in E if v in e] for v in range(n)]
    I1=[all(not(t[a]<t[v] and t[b]<t[v]) for a,b in byv[v]) for v in range(n)]
    cnt=0
    for v in range(n):
        if I1[v]: cnt+=1; continue
        ok=True
        for a,b in byv[v]:
            res=[u for u in (a,b) if not I1[u]]
            if not res: ok=False;break
            if all(s[u]<s[v] for u in res): ok=False;break
        cnt+=ok
    return cnt
def implied(n,E,T=3000,seed=1):
    rng=random.Random(seed); return 9*sum(a2(n,E,rng) for _ in range(T))/T/(12*n-3*len(E))
if __name__=="__main__":
    for f in sys.argv[1:]:
        reps=[parse_canon(l[2:]) for l in open(f) if l.startswith("C ")][:20]
        print(f.split('/')[-1],"min %.4f"%min(implied(n,E) for n,E in reps))
