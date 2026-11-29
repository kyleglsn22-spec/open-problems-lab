import os
import pickle, random
from ortools.linear_solver import pywraplp
from flowlp import deg, data
def vtype2(d,E,v,inc):
    # radius-2 profile: for each edge at v, for each mate, its level-1 profile
    def p1(u): return (d[u],tuple(sorted(tuple(sorted(d[w] for w in e if w!=u)) for e in inc[u])))
    return (d[v],tuple(sorted(tuple(sorted(p1(u) for u in e if u!=v)) for e in inc[v])))
def build(dat):
    out=[]
    for n,E,P in dat:
        d=deg(n,E); inc=[[e for e in E if v in e] for v in range(n)]
        T=[vtype2(d,E,v,inc) for v in range(n)]
        out.append((n,E,P,d,T))
    return out
def solve(train,test=None,mcslack=0.01):
    s=pywraplp.Solver.CreateSolver("GLOP"); c=s.NumVar(0,1,"c"); F={}
    def phi(a,b,create=True):
        if a==b: return 0
        if (b,a) in F: return -F[(b,a)]
        if (a,b) not in F:
            if not create: return None
            F[(a,b)]=s.NumVar(-3,3,"")
        return F[(a,b)]
    for n,E,P,d,T in train:
        for v in range(n):
            recv=sum(phi(T[u],T[v]) for e in E if v in e for u in e if u!=v)
            s.Add(P[v]+mcslack-c*(12-d[v])/9+recv>=0)
    s.Maximize(c); s.Solve(); cv=c.solution_value()
    ntypes=len({t for x in train for t in x[4]})
    res=None
    if test:
        # min over test graphs of implied c using learned flows; unknown pairs -> 0 flow
        worst=9; unk=0
        for n,E,P,d,T in test:
            for v in range(n):
                recv=0
                for e in E:
                    if v in e:
                        for u in e:
                            if u==v: continue
                            f=phi(T[u],T[v],False)
                            if f is None: unk+=1
                            else: recv+= f if isinstance(f,(int,float)) else f.solution_value()
                worst=min(worst,(P[v]+mcslack+recv)*9/(12-d[v]))
        res=(worst,unk)
    return cv,ntypes,res
B=build(data); random.Random(1).shuffle(B); h=len(B)//2
print("train c %.4f types %d test(min implied, unknown pairs) %s"%solve(B[:h],B[h:]))
