import os
# Hill-climb for violators of B: 11*tau <= 3n + 2m, in classes of linear 3-graphs with max degree <= D.
import random, sys, itertools
from ortools.sat.python import cp_model
def tau(n, E):
    if not E: return 0
    md = cp_model.CpModel(); x=[md.NewBoolVar('') for _ in range(n)]
    for e in E: md.AddBoolOr([x[v] for v in e])
    md.Minimize(sum(x)); s=cp_model.CpSolver(); s.parameters.num_workers=1
    s.Solve(md); return int(s.ObjectiveValue())
def sparse_ok(n,E):
    # e[S] <= |S|-2 for all S with |S|>=2 : check via max over S of e[S]-|S| ; brute force by closure: only need S = union of edge sets
    # use flow-free brute: try all subsets of edges up to size? n small -> check via ILP
    md=cp_model.CpModel(); y=[md.NewBoolVar('') for _ in range(n)]; z=[md.NewBoolVar('') for _ in E]
    for j,e in enumerate(E):
        for v in e: md.AddImplication(z[j],y[v])
    md.Add(sum(y)>=2); md.Maximize(sum(z)-sum(y)); s=cp_model.CpSolver(); s.parameters.num_workers=1; s.Solve(md)
    return s.ObjectiveValue() <= -2
F7=None
def has_f7(n,E):
    # F7: 7 edges on 7 vertices, every pair in exactly one edge. Check 7-vertex subsets spanned by 7 edges.
    Es=[frozenset(e) for e in E]; inc={v:[e for e in Es if v in e] for v in range(n)}
    for v in range(n):
        if len(inc[v])<3: continue
        for trio in itertools.combinations(inc[v],3):
            S=frozenset().union(*trio)
            if len(S)!=7: continue
            if sum(1 for e in Es if e<=S)>=7: return True
    return False
def linear_ok(E):
    seen=set()
    for e in E:
        for p in itertools.combinations(sorted(e),2):
            if p in seen: return False
            seen.add(p)
    return True
def connected(n,E):
    adj={v:set() for v in range(n)}
    for e in E:
        for a in e:
            adj[a]|=set(e)
    st=[0]; vis={0}
    while st:
        v=st.pop()
        for w in adj[v]:
            if w not in vis: vis.add(w); st.append(w)
    return len(vis)==n
def ok(n,E,D,cls):
    deg=[0]*n
    for e in E:
        for v in e: deg[v]+=1
    if max(deg)>D or min(deg)==0: return False
    if not linear_ok(E): return False
    if not connected(n,E): return False
    if cls>=1 and has_f7(n,E): return False
    if cls>=2 and not sparse_ok(n,E): return False
    if cls==0 and all(d==3 for d in deg): return False
    return True
def slack(n,E): return 3*n+2*len(E)-11*tau(n,E)
def run(n,D,cls,iters,seed):
    rng=random.Random(seed); best=None
    allt=list(itertools.combinations(range(n),3))
    E=[]
    while True:
        # random greedy fill
        E=[]; rng.shuffle(allt)
        for t in allt:
            E2=E+[t]
            deg=[0]*n
            for e in E2:
                for v in e: deg[v]+=1
            if max(deg)<=D and linear_ok(E2) and (cls<2 or len(E2)<=n-2): E=E2
        if ok(n,E,D,cls): break
        # drop random edges until ok
        for _ in range(20):
            if ok(n,E,D,cls): break
            E.pop(rng.randrange(len(E)))
        if ok(n,E,D,cls): break
    cur=slack(n,E); best=(cur,list(E))
    for it in range(iters):
        E2=list(E)
        r=rng.random()
        if r<0.4 and E2: E2.pop(rng.randrange(len(E2)))
        if r>0.2:
            for _ in range(rng.randint(1,2)):
                E2.append(tuple(sorted(rng.sample(range(n),3))))
        if rng.random()<0.3 and E2: E2.pop(rng.randrange(len(E2)))
        if not ok(n,E2,D,cls): continue
        s=slack(n,E2)
        if s<=cur or rng.random()<0.05:
            E,cur=E2,s
            if s<best[0]: best=(s,list(E2))
            if s<0:
                print("VIOLATOR",n,len(E2),s,E2,flush=True); return best
    return best
if __name__=="__main__":
    n,D,cls,iters=map(int,sys.argv[1:5])
    for seed in range(int(sys.argv[5])):
        b=run(n,D,cls,iters,seed); print(n,D,cls,seed,"best slack",b[0],"m",len(b[1]),flush=True)
