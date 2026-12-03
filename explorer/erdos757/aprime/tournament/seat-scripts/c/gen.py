"""Enumerate connected members of class C (linear, e[S]<=|S|-2, F7-free) up to NMAX points, dedupe by a strong invariant
(colour refinement hash; NOT a proven canonical form -> counts are compared with the lab's census counts)."""
import sys, itertools, collections, pickle, hashlib
from lib import has_f7, has_q8
def sparse_ok(E,f):
    demands=[f,f,f]+list(E); match={}
    def aug(i,seen):
        for v in demands[i]:
            if v in seen: continue
            seen.add(v)
            if v not in match or aug(match[v],seen):
                match[v]=i; return True
        return False
    return all(aug(i,set()) for i in range(len(demands)))
def inv(n,E):
    inc=[[] for _ in range(n)]
    for i,e in enumerate(E):
        for v in e: inc[v].append(i)
    cv=[len(inc[v]) for v in range(n)]; ce=[0]*len(E)
    for _ in range(6):
        ce=[hash(tuple(sorted(cv[v] for v in e))) for e in E]
        cv=[hash((cv[v],tuple(sorted(ce[i] for i in inc[v])))) for v in range(n)]
    # pair refinement: for each vertex individualised? add 2-level: multiset of (cv, sorted cv of second neighbours)
    return (n,len(E),tuple(sorted(cv)),tuple(sorted(ce)))
def inv2(n,E):
    # individualisation-refinement invariant: for each vertex v, refine with v marked; collect sorted results
    inc=[[] for _ in range(n)]
    for i,e in enumerate(E):
        for v in e: inc[v].append(i)
    res=[]
    for s in range(n):
        cv=[(len(inc[v]),v==s) for v in range(n)]
        for _ in range(5):
            ce=[hash(tuple(sorted(cv[v] for v in e))) for e in E]
            cv=[hash((cv[v],tuple(sorted(ce[i] for i in inc[v])))) for v in range(n)]
        res.append(hash(tuple(sorted(cv))))
    return (n,len(E),tuple(sorted(res)))
def norm(E):
    V=sorted(set(v for e in E for v in e)); idx={v:i for i,v in enumerate(V)}
    return len(V),tuple(sorted(tuple(sorted(idx[x] for x in e)) for e in E))
def enumerate_classes(NMAX):
    level=[(3,((0,1,2),))]; out=list(level); seen=set()
    while level:
        nxt=[]
        for n,E in level:
            pairs=set()
            for e in E:
                for p in itertools.combinations(e,2): pairs.add(p)
            cands=set()
            for k in (1,2,3):
                if n+3-k>NMAX: continue
                for old in itertools.combinations(range(n),k):
                    cands.add(tuple(sorted(old+tuple(range(n,n+3-k)))))
            for f in cands:
                if any(p in pairs for p in itertools.combinations(f,2)): continue
                if not sparse_ok(E,f): continue
                n2,E2=norm(E+(f,))
                if has_f7(n2,E2): continue
                key=inv2(n2,E2)
                if key in seen: continue
                seen.add(key); nxt.append((n2,E2))
        out+=nxt; level=nxt
        print('level edges',len(level[0][1]) if level else '-',len(level),file=sys.stderr,flush=True)
    return out
if __name__=='__main__':
    NMAX=int(sys.argv[1])
    cl=enumerate_classes(NMAX)
    pickle.dump(cl,open(f'classesC_{NMAX}.pkl','wb'))
    c=collections.Counter(n for n,E in cl); print('C counts by n',sorted(c.items()))
    q=[(n,E) for n,E in cl if not has_q8(n,E)]
    print('Q8-free total',len(q), sorted(collections.Counter(n for n,E in q).items()))
