"""Critic's own helpers (independent of seats' code)."""
from itertools import combinations
import collections

def linear(E):
    seen=set()
    for e in E:
        if len(set(e))!=3: return False
        for p in combinations(sorted(e),2):
            if p in seen: return False
            seen.add(p)
    return True

def links(E):
    L=collections.defaultdict(list)
    for e in E:
        for x in e: L[x].append(tuple(v for v in e if v!=x))
    return L

def has_f7(E):
    S=set(tuple(sorted(e)) for e in E); L=links(E)
    for x,l in L.items():
        for p,q,r in combinations(l,3):
            W=set(p)|set(q)|set(r)
            if len(W)!=6: continue
            for i in p:
                for j in q:
                    for k in r:
                        e1=tuple(sorted((i,j,k))); e2=tuple(sorted(W-set(e1)))
                        if e1 in S and e2 in S: return True
    return False

def has_q8(E):
    L=links(E)
    for x,l in L.items():
        if len(l)<3: continue
        for p,q,r in combinations(l,3):
            W=set(p)|set(q)|set(r)
            if len(W)!=6: continue
            for y,ly in L.items():
                if y==x or y in W: continue
                cov=set()
                for s in ly:
                    if set(s)<=W: cov|=set(s)
                if cov==W: return True
    return False

def indep_add(F,f):
    """F independent in count matroid (|F'|<=|V(F')|-2); is F+f?  Hall: f demands 3, others 1."""
    demands=[f,f,f]+list(F); match={}
    def aug(i,seen):
        for v in demands[i]:
            if v in seen: continue
            seen.add(v)
            if v not in match or aug(match[v],seen):
                match[v]=i; return True
        return False
    # must hold for every edge taking the role of f, but if F independent only f needs checking
    for i in range(len(demands)):
        if not aug(i,set()): return False
    return True

def rank(E):
    F=[]
    for e in E:
        if indep_add(F,e): F.append(e)
    return len(F)

def sparse(E): return rank(E)==len(E)

def is_circuit(E):
    E=list(E)
    if sparse(E): return False
    return all(sparse(E[:i]+E[i+1:]) for i in range(len(E)))

def tau(E, want=False):
    E=[tuple(e) for e in E]
    if not E: return (0,[]) if want else 0
    pts=sorted(set(v for e in E for v in e)); idx={v:i for i,v in enumerate(pts)}
    masks=[sum(1<<idx[v] for v in e) for e in E]
    n=len(pts)
    best=[n+1,None]
    def lb(unc):
        used=0;c=0
        for m in unc:
            if not m&used: used|=m;c+=1
        return c
    def rec(unc,k,T):
        if not unc:
            if k<best[0]: best[0]=k; best[1]=T
            return
        if k+lb(unc)>=best[0]: return
        cnt=collections.Counter()
        for m in unc:
            mm=m
            while mm:
                b=mm&-mm; cnt[b]+=1; mm^=b
        # branch on edge minimizing max cnt -> few branches; order by cnt
        e=min(unc,key=lambda m: sum(cnt[b] for b in (m&-m, (m&(m-1))&-(m&(m-1)), m&(m-1)&((m&(m-1))-1))))
        bs=[]; mm=e
        while mm: b=mm&-mm; bs.append(b); mm^=b
        bs.sort(key=lambda b:-cnt[b])
        excl=0
        for b in bs:
            rec([m&~excl for m in unc if not m&b],k+1,T|b)
            excl|=b   # subsequent branches exclude b
            if any((m&~excl)==0 for m in unc if not (m&b) ): pass
        return
    # simpler safe version without exclusion trick
    def rec2(unc,k,T):
        if not unc:
            if k<best[0]: best[0]=k; best[1]=T
            return
        if k+lb(unc)>=best[0]: return
        cnt=collections.Counter()
        for m in unc:
            mm=m
            while mm:
                b=mm&-mm; cnt[b]+=1; mm^=b
        def sc(m):
            s=0; mm=m
            while mm: b=mm&-mm; s+=cnt[b]; mm^=b
            return s
        e=max(unc,key=sc)
        bs=[]; mm=e
        while mm: b=mm&-mm; bs.append(b); mm^=b
        bs.sort(key=lambda b:-cnt[b])
        for b in bs:
            rec2([m for m in unc if not m&b],k+1,T|b)
    rec2(masks,0,0)
    if want: return best[0],[pts[i] for i in range(n) if best[1]>>i&1]
    return best[0]

def tau_brute(n,E):
    from itertools import combinations as C
    for k in range(n+1):
        for T in C(range(n),k):
            s=set(T)
            if all(s&set(e) for e in E): return k

def parse(s):
    import re
    return [tuple(int(x) for x in t.split(',')) for t in re.findall(r'\(([\d,\s]+)\)',s)]
