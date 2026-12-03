import gzip, itertools, sys
from itertools import combinations
NT=(__import__('os').path.dirname(__import__('os').path.abspath(__file__))+'/../../../../tight/results/near_tight_classes.log.gz')
def near_tight():
    for line in gzip.open(NT,'rt'):
        if not line.startswith('CLASS'): continue
        head, rest = line.split(')',1)
        cell = tuple(int(x) for x in head.split('(')[1].split(','))
        toks = rest.split()
        E = [tuple(int(x) for x in t.split('.')) for t in toks if '.' in t]
        yield cell, toks[1], E
def links(n,E):
    L=[[] for _ in range(n)]
    for e in E:
        for x in e: L[x].append(tuple(v for v in e if v!=x))
    return L
def has_q8(n,E):
    L=links(n,E)
    for x in range(n):
        if len(L[x])<3: continue
        for p,q,r in combinations(L[x],3):
            W=set(p)|set(q)|set(r)
            if len(W)!=6: continue
            for y in range(n):
                if y==x or y in W: continue
                cov=set()
                for s in L[y]:
                    if set(s)<=W: cov|=set(s)
                if cov==W: return True
    return False
def has_f7(n,E):
    L=links(n,E); ES=set(tuple(sorted(e)) for e in E)
    for x in range(n):
        for p,q,r in combinations(L[x],3):
            W=set(p)|set(q)|set(r)
            if len(W)!=6: continue
            for i in p:
                for j in q:
                    for k in r:
                        e1=tuple(sorted((i,j,k))); e2=tuple(sorted(W-set(e1)))
                        if e1 in ES and e2 in ES: return True
    return False
def tau(n,E):
    # exact min transversal by branch and bound
    E=[tuple(e) for e in E]
    best=[n]
    def rec(edges,k):
        if k>=best[0]: return
        if not edges: best[0]=k; return
        # lower bound: greedy disjoint edges
        used=set(); lb=0
        for e in edges:
            if not (set(e)&used): used|=set(e); lb+=1
        if k+lb>=best[0]: return
        # branch on edge with points of highest degree
        deg={}
        for e in edges:
            for v in e: deg[v]=deg.get(v,0)+1
        e=min(edges,key=lambda e:-max(deg[v] for v in e))
        banned=[]
        for v in sorted(e,key=lambda v:-deg[v]):
            rec([f for f in edges if v not in f and not (set(f)&set(banned)) or (v not in f)],k+1) if False else rec([f for f in edges if v not in f],k+1)
    rec(E,0)
    return best[0]
def min_defect(n,E,cap):
    """min over 3-colourings of sum_e (3-#colours on e); search only for <=cap; returns value or None (>cap)."""
    inc=[[] for _ in range(n)]
    for i,e in enumerate(E):
        for v in e: inc[v].append(i)
    # order: BFS-ish by constraint
    order=[]; seen=set()
    verts=[v for v in range(n) if inc[v]]
    cntE=[0]*len(E)
    while len(order)<len(verts):
        bestv=None;bs=-1
        for v in verts:
            if v in seen: continue
            sc=sum(cntE[i] for i in inc[v])*10+len(inc[v])
            if sc>bs: bs=sc;bestv=v
        order.append(bestv); seen.add(bestv)
        for i in inc[bestv]: cntE[i]+=1
    col=[-1]*n
    best=[cap+1]
    def edge_def(i):
        cs=[col[v] for v in E[i] if col[v]>=0]
        return len(cs)-len(set(cs))
    def rec(idx,d):
        if d>=best[0]: return
        if idx==len(order): best[0]=d; return
        v=order[idx]
        opts=[]
        maxc = 3 if idx>0 else 1
        for c in range(maxc):
            before=sum(edge_def(i) for i in inc[v])
            col[v]=c
            after=sum(edge_def(i) for i in inc[v])
            col[v]=-1
            opts.append((after-before,c))
        opts.sort()
        for dd,c in opts:
            if d+dd>=best[0]: break
            col[v]=c; rec(idx+1,d+dd); col[v]=-1
    rec(0,0)
    return best[0] if best[0]<=cap else None
