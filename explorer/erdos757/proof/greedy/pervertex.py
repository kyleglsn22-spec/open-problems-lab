import os
import sys, random, glob
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),"..","..","cell25"))
from engine import parse_canon
def gset(n,byv,order):
    inc=[False]*n
    for v in order:
        inc[v]=all(not(inc[a] and inc[b]) for a,b in byv[v])
    return inc
if __name__=="__main__":
  worst={1:9,2:9,3:9}
  for f in sorted(glob.glob(os.path.join(os.path.dirname(os.path.abspath(__file__)),"out","cells")+"/cell_*_D3.txt")):
      for n,E in [parse_canon(l[2:]) for l in open(f) if l.startswith("C ")][:60]:
          byv=[[tuple(u for u in e if u!=v) for e in E if v in e] for v in range(n)]
          cnt=[0]*n; T=3000; rng=random.Random(3); o=list(range(n))
          for _ in range(T):
              rng.shuffle(o); g=gset(n,byv,o)
              for v in range(n): cnt[v]+=g[v]
          for v in range(n):
              d=len(byv[v]); r=9*cnt[v]/T/(12-d)
              if r<worst[d]: worst[d]=r; print(d,"%.4f"%r,f.split('/')[-1],flush=True)
  print(worst)
