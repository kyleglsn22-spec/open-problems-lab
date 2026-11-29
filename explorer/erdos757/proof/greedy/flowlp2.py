import os
import sys, pickle
from ortools.linear_solver import pywraplp
from flowlp import deg, vtype, data
def solve(level,R,mcslack=0.01):
    s=pywraplp.Solver.CreateSolver("GLOP"); c=s.NumVar(0,1,"c"); F={}
    def phi(a,b):
        if a==b: return 0
        if (b,a) in F: return -F[(b,a)]
        if (a,b) not in F: F[(a,b)]=s.NumVar(-3,3,"")
        return F[(a,b)]
    for n,E,P in data:
        d=deg(n,E); T=[vtype(level,d,E,v) for v in range(n)]
        adj=[set() for _ in range(n)]
        for e in E:
            for u in e: adj[u]|=set(e)
        for v in range(n):
            # vertices at distance exactly r, r<=R, flow keyed by (r,type u,type v)
            dist={v:0}; fr=[v]
            for r in range(1,R+1):
                nf=[]
                for x in fr:
                    for y in adj[x]:
                        if y not in dist: dist[y]=r; nf.append(y)
                fr=nf
            recv=0
            for u,r in dist.items():
                if r>0: recv=recv+phi((r,)+T[u],(r,)+T[v])
            s.Add(P[v]+mcslack-c*(12-d[v])/9+recv>=0)
    s.Maximize(c); st=s.Solve(); return c.solution_value(), len(F)
for lv,R in ((0,2),(0,3),(1,2)): print("level",lv,"R",R,"max c %.4f nvars %d"%solve(lv,R),flush=True)
