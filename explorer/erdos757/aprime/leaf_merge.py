"""README Lemma 12 data: in each tight Q8 leaf case of class C (near-tight log), take K = H - {u,a}, p = b (a leaf of K),
q = c or d (never together with b), N = K - p - q, and N' = N plus one new point y joined to the link pairs of p and q.
Reports deg q, slack(N') and the first class rule N' breaks. usage: python3 leaf_merge.py (a few minutes)
"""
import gzip,collections,sys
import os; HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE)
from aprime_core import H, alpha, has_q8, has_f7
def check(n,E):
    h=H(n); why=None
    for e in E:
        if not h.linear_ok(e): return 'lin'
        h.add(e)
    for e in E:
        h.remove(e)
        if not h.sparse_ok(e): h.add(e); return 'sparse'
        h.add(e)
    if has_f7(h): return 'F7'
    if has_q8(h): return 'Q8'
    return 'inQ'
seen=set(); st=collections.Counter()
for line in gzip.open(os.path.join(HERE,'..','tight','results','near_tight_classes.log.gz'),'rt'):
    if not line.startswith('CLASS'): continue
    head,rest=line.split(')',1); n,m,t=map(int,head.split('(')[1].split(','))
    E=tuple(sorted(tuple(map(int,x.split('.'))) for x in rest.split() if x.count('.')==2 and x[0].isdigit()))
    if (n,E) in seen or 3*n+m-9*t!=0: continue
    seen.add((n,E))
    deg=collections.Counter(v for e in E for v in e)
    for u in [v for v in range(n) if deg[v]==1]:
        e=[f for f in E if u in f][0]; a,b=[x for x in e if x!=u]
        if deg[a]!=2 or deg[b]!=2: continue
        ea=[f for f in E if a in f and f!=e][0]
        K=[f for f in E if not set(f)&{u,a}]
        eb=[f for f in K if b in f][0]
        for q in set(ea)-{a}:
            if q in eb: continue
            qe=[f for f in K if q in f]
            pairs=[tuple(v for v in eb if v!=b)]+[tuple(v for v in f if v!=q) for f in qe]
            N=[f for f in K if b not in f and q not in f]
            y=n
            Np=N+[tuple(sorted(P+(y,))) for P in pairs]
            V=sorted({v for f in Np for v in f}); idx={v:i for i,v in enumerate(V)}
            E2=[tuple(sorted(idx[x] for x in f)) for f in Np]
            # slack of N'
            al=alpha(len(V),E2); s=3*len(V)+len(E2)-9*(len(V)-al)
            st[(len(qe),check(len(V),E2),s)]+=1
for k,v in sorted(st.items()): print(v,'deg q=%d blocker=%s slack(N\')=%d'%k)
