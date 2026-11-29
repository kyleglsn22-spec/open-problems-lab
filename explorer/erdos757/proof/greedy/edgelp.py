import sys, random, glob, pickle, os
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),"..","..","cell25"))
from engine import parse_canon
from ortools.linear_solver import pywraplp
from pervertex import gset
def collect(T=2000,per=60):
    data=[]
    for f in sorted(glob.glob(os.path.join(os.path.dirname(os.path.abspath(__file__)),"out","cells")+"/cell_*_D3.txt")):
        for n,E in [parse_canon(l[2:]) for l in open(f) if l.startswith("C ")][:per]:
            byv=[[tuple(u for u in e if u!=v) for e in E if v in e] for v in range(n)]
            cnt=[0]*n; rng=random.Random(3); o=list(range(n))
            for _ in range(T):
                rng.shuffle(o); g=gset(n,byv,o)
                for v in range(n): cnt[v]+=g[v]
            data.append((n,E,[c/T for c in cnt]))
    return data
if os.path.exists("pv.pkl"): data=pickle.load(open("pv.pkl","rb"))
else: data=collect(); pickle.dump(data,open("pv.pkl","wb"))
def deg(n,E):
    d=[0]*n
    for e in E:
        for v in e: d[v]+=1
    return d
def etype(d,e,v):
    o=sorted(d[u] for u in e if u!=v); return (d[v],o[0],o[1])
def feasible(c,slackmc=0.0):
    s=pywraplp.Solver.CreateSolver("GLOP"); W={}
    def w(t):
        if t not in W: W[t]=s.NumVar(-5,5,str(t))
        return W[t]
    edgecons=set()
    for n,E,P in data:
        d=deg(n,E)
        for e in E:
            key=tuple(sorted(d[u] for u in e))
            if key in edgecons: continue
            edgecons.add(key)
            # sum over the three vertex-roles of w = 1 (roles by (dv,others))
            s.Add(sum(w(etype(d,e,v)) for v in e)==1)
        for v in range(n):
            s.Add(P[v]+slackmc >= 4*c/3 - (c/3)*sum(w(etype(d,e,v)) for e in E if v in e))
    st=s.Solve(); return st==0, {k:W[k].solution_value() for k in W} if st==0 else None
lo,hi=0.45,0.6
for _ in range(20):
    mid=(lo+hi)/2
    if feasible(mid,0.01)[0]: lo=mid
    else: hi=mid
print("max c (degree-typed edge discharging, mc slack .01):",round(lo,4))
ok,W=feasible(lo-0.001,0.01); print(W)
