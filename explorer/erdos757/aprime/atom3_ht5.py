"""ATOM3.md section 10: connected slack-1 classes carrying the hub-degree-1 profile on five points x1, x2, x3, p, q.
usage: python3 atom3_ht5.py CLASSES.pkl"""
import pickle, itertools, collections, sys
if len(sys.argv) < 2: sys.exit(__doc__)
cls=pickle.load(open(sys.argv[1],'rb'))   # connected Q8-free classes, e.g. from make_classes_pkl.py 11
def mts(n,E):
    for k in range(n+1):
        out=[frozenset(T) for T in itertools.combinations(range(n),k) if all(set(T)&set(e) for e in E)]
        if out: return k,out
stat=collections.Counter(); ex=[]
for n,E in cls:
    if n<5: continue
    t,T=mts(n,E)
    if 3*n+len(E)-9*t!=1: continue
    Es=[set(e) for e in E]
    coed=lambda a,b: any(a in e and b in e for e in Es)
    found=0
    for p,q in itertools.combinations(range(n),2):
        if coed(p,q): continue
        good=[S for S in T if p in S or q in S]
        cand=[v for v in range(n) if v not in (p,q) and any(v in S for S in good)]
        for xs in itertools.combinations(cand,3):
            if set(xs) in Es: continue
            if any(len(S&set(xs))>=2 for S in good): continue
            found+=1
            if len(ex)<5: ex.append((n,E,xs,(p,q)))
    stat[(n,found>0)]+=1
for k in sorted(stat): print(k,stat[k])
for e in ex: print(e)
