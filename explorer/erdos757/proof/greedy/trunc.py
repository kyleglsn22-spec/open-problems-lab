import os
import sys, random, glob
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),"..","..","cell25"))
from engine import parse_canon
def Ik(n,E,pos,K):
    byv=[[tuple(u for u in e if u!=v) for e in E if v in e] for v in range(n)]
    prev=[True]*n; out=[]
    for k in range(1,K+1):
        cur=[all(not(pos[a]<pos[v] and pos[b]<pos[v] and prev[a] and prev[b]) for a,b in byv[v]) for v in range(n)]
        out.append(sum(cur)); prev=cur
    return out
def run(n,E,T=3000,K=7,seed=1):
    rng=random.Random(seed); acc=[0]*K
    for _ in range(T):
        p=list(range(n)); rng.shuffle(p)
        r=Ik(n,E,p,K)
        for i in range(K): acc[i]+=r[i]
    w=(12*n-3*len(E))/9
    return [round(a/T/w,4) for a in acc]
if __name__=="__main__":
    for f in sys.argv[1:]:
        for n,E in [parse_canon(l[2:]) for l in open(f) if l.startswith("C ")][:3]:
            print(f.split('/')[-1], run(n,E))
