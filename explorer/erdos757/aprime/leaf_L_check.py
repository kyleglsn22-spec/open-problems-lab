"""Data check for README Theorem 7 remark: for every leaf u (edge uab, d(a)=d(b)=2) of every exactly tight class in the
near-tight log, L = H - {u,a,b}: components, which contain the gadget points X, their slack, how many points of X are
essential (in some minimum transversal), and Q8 presence. usage: python3 leaf_L_check.py (about 10 minutes)
"""
import os
import gzip, collections, sys
from itertools import combinations
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from aprime_core import H, has_q8, alpha
def build(n,E):
    h=H(n)
    for e in E: h.add(tuple(sorted(e)))
    return h
def comps(V,E):
    par={v:v for v in V}
    def f(x):
        while par[x]!=x: x=par[x]
        return x
    for e in E:
        for x in e[1:]: par[f(x)]=f(e[0])
    C=collections.defaultdict(set)
    for v in V: C[f(v)].add(v)
    return list(C.values())
def mts(V,E,t):
    V=sorted(V)
    return [set(S) for S in combinations(V,t) if all(set(S)&set(e) for e in E)]
seen=set(); st=collections.Counter(); ex=0
for line in gzip.open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'tight', 'results', 'near_tight_classes.log.gz'), 'rt'):
    if not line.startswith('CLASS'): continue
    head, rest = line.split(')',1); n,m,t = map(int, head.split('(')[1].split(','))
    E=tuple(sorted(tuple(map(int,x.split('.'))) for x in rest.split() if x.count('.')==2 and x[0].isdigit()))
    if (n,E) in seen: continue
    seen.add((n,E)); s=3*n+m-9*t
    if s!=0: continue
    deg=collections.Counter(v for e in E for v in e)
    for u in [v for v in range(n) if deg[v]==1]:
        e=[e for e in E if u in e][0]; a,b=[x for x in e if x!=u]
        if deg[a]!=2 or deg[b]!=2: continue
        ea=[f for f in E if a in f and f!=e][0]; eb=[f for f in E if b in f and f!=e][0]
        X=(set(ea)|set(eb))-{a,b}
        V=set(range(n))-{u,a,b}; EL=[f for f in E if not (set(f)&{u,a,b})]
        desc=[]
        for C in comps(V,EL):
            EC=[f for f in EL if set(f)<=C]
            if not EC: desc.append(('iso',len(C & X))); continue
            idx={v:i for i,v in enumerate(sorted(C))}
            al=alpha(len(C),[tuple(idx[x] for x in f) for f in EC]); tc=len(C)-al
            sc=3*len(C)+len(EC)-9*tc
            if C & X:
                M=mts(C,EC,tc); ess=set().union(*M)
                hq=has_q8(build(len(C),[tuple(idx[x] for x in f) for f in EC]))
                desc.append((len(C),len(EC),sc,'X in comp',len(C&X),'X essential',len(C&X&ess),'Q8' if hq else 'noQ8'))
            else: desc.append((len(C),len(EC),sc,'no X'))
        st[tuple(sorted(map(str,desc)))]+=1
for k,v in sorted(st.items(), key=lambda kv:-kv[1])[:15]: print(v,k)
