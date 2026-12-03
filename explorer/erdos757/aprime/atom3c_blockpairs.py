"""For each 14-point block X and degree-2 point x: in U = X - x, count disjoint pairs of non-co-edged point pairs that no
minimum transversal of U meets together (757-65, ATOM3C.md §6 Lemma C6 reading, data). usage: python3 atom3c_blockpairs.py"""
import sys, itertools, collections
import os; A=os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."); sys.path.insert(0,A+"/slack"); sys.path.insert(0,A+"/aprime")
import blocks
from aprime_core import alpha
def norm(E):
    V=sorted({v for e in E for v in e}); idx={v:i for i,v in enumerate(V)}
    return len(V),[tuple(sorted(idx[v] for v in e)) for e in E],V
def mintrans(n,E):
    t=n-alpha(n,E); out=[]
    for T in itertools.combinations(range(n),t):
        S=set(T)
        if all(S&set(e) for e in E): out.append(S)
    return t,out
for name,Ab in blocks.BLOCKS.items():
    E0=[tuple(e) for e in blocks.aps(Ab)]
    n,E,V=norm(E0)
    deg=collections.Counter(v for e in E for v in e)
    seen=set()
    for x in range(n):
        if deg[x]!=2: continue
        U=[e for e in E if x not in e]; keep=[v for v in range(n) if v!=x]
        m,UE,UV=norm(U)  # U may lose isolated? all pts of block have deg>=2 so fine
        assert m==n-1
        t,MT=mintrans(m,UE)
        inedge=set(frozenset(p) for e in UE for p in itertools.combinations(e,2))
        pairs=[frozenset(p) for p in itertools.combinations(range(m),2) if frozenset(p) not in inedge]
        meet={P:[i for i,T in enumerate(MT) if T&P] for P in pairs}
        bad=0
        for P,Pp in itertools.combinations(pairs,2):
            if P&Pp: continue
            if not set(meet[P])&set(meet[Pp]): bad+=1
        print(name,"x",x,"tau(U)",t,"#minT",len(MT),"#pairs",len(pairs),"jointly-unmeetable pair-pairs:",bad,flush=True)
