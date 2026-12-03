import sys, itertools
sys.path.insert(0,(__import__('os').path.dirname(__import__('os').path.abspath(__file__))+'/../../../../slack'))
import blocks as _b
def block_edges():
    out={}
    for name,A in _b.BLOCKS.items():
        E=_b.aps(A); V=sorted(A); idx={v:i for i,v in enumerate(V)}
        out[name]=[tuple(sorted(idx[v] for v in e)) for e in E]
    return out
def tau_bf(n,E):
    # brute force min transversal (n<=~22)
    masks=[sum(1<<v for v in e) for e in E]
    for k in range(n+1):
        for S in itertools.combinations(range(n),k):
            m=sum(1<<v for v in S)
            if all(m&x for x in masks): return k
def min_transversals(n,E):
    masks=[sum(1<<v for v in e) for e in E]
    for k in range(n+1):
        res=[S for S in itertools.combinations(range(n),k) if all(sum(1<<v for v in S)&x for x in masks)]
        if res: return res
def auts(n,E):
    Es=set(frozenset(e) for e in E)
    deg=[sum(v in e for e in E) for v in range(n)]
    adj=[[e for e in E if v in e] for v in range(n)]
    res=[]
    def rec(p):
        i=len(p)
        if i==n: res.append(tuple(p)); return
        for w in range(n):
            if w in p or deg[w]!=deg[i]: continue
            p.append(w)
            ok=True
            for e in adj[i]:
                if max(e)<=i and frozenset(p[v] for v in e) not in Es: ok=False;break
            if ok: rec(p)
            p.pop()
    rec([])
    return res
