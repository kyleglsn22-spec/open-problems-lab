import os
import sys, pickle
from ortools.linear_solver import pywraplp
data=pickle.load(open("pv.pkl","rb"))
def deg(n,E):
    d=[0]*n
    for e in E:
        for v in e: d[v]+=1
    return d
def vtype(level,d,E,v):
    if level==0: return (d[v],)
    prof=sorted(tuple(sorted(d[u] for u in e if u!=v)) for e in E if v in e)
    return (d[v],tuple(prof))
def solve(level,mcslack=0.01):
    s=pywraplp.Solver.CreateSolver("GLOP"); c=s.NumVar(0,1,"c"); F={}
    def phi(a,b):  # net flow from type a to type b, antisymmetric
        if a==b: return 0
        if (b,a) in F: return -F[(b,a)]
        if (a,b) not in F: F[(a,b)]=s.NumVar(-3,3,"")
        return F[(a,b)]
    rows=set()
    for n,E,P in data:
        d=deg(n,E); T=[vtype(level,d,E,v) for v in range(n)]
        for v in range(n):
            recv=0
            for e in E:
                if v in e:
                    for u in e:
                        if u!=v: recv=recv+phi(T[u],T[v])
            key=(T[v],round(P[v],3),str(recv))
            s.Add(P[v]+mcslack-c*(12-d[v])/9+recv>=0)
    s.Maximize(c); st=s.Solve(); return c.solution_value(), len(F)
if __name__=="__main__":
 for lv in (0,1): print("level",lv,"max c %.4f nvars %d"%solve(lv))
