import os
import sys, random, glob, re
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),"..","..","cell25"))
from engine import parse_canon
from greedy_mc import mc
res=[]
for f in sorted(glob.glob(os.path.join(os.path.dirname(os.path.abspath(__file__)),"out","cells")+"/cell_*_D3.txt")):
    reps=[parse_canon(l[2:]) for l in open(f) if l.startswith("C ")]
    for n,E in reps[:300]:
        g=mc(n,E,1500)
        w=12*n-3*len(E)
        res.append((9*g/w,f.split('/')[-1],n,len(E),E))
res.sort()
for r in res[:15]: print("%.4f"%r[0],r[1],r[2],r[3])
print("count",len(res))
