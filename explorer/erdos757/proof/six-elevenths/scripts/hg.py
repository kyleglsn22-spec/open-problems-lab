import itertools, random
def tau(edges, n):
    E=[sum(1<<v for v in e) for e in edges]
    best=[n+1]
    def rec(chosen, k):
        if k>=best[0]: return
        for e in E:
            if not e & chosen:
                # lower bound: greedy disjoint edges
                lb=0; cov=chosen
                for f in E:
                    if not f & cov: lb+=1; cov|=f
                if k+lb>=best[0]: return
                m=e
                while m:
                    b=m&-m; rec(chosen|b,k+1); m^=b
                return
        best[0]=k
    rec(0,0); return best[0]
def f7free(edges):
    inc={}
    for e in edges:
        for v in e: inc.setdefault(v,[]).append(frozenset(e))
    S=set(frozenset(e) for e in edges)
    for r,es in inc.items():
        if len(es)<3: continue
        for a,b,c in itertools.combinations(es,3):
            A=list(a-{r});B=list(b-{r});C=list(c-{r})
            for i in (0,1):
              for j in (0,1):
                for k in (0,1):
                  if frozenset((A[i],B[j],C[k])) in S and frozenset((A[1-i],B[1-j],C[1-k])) in S: return False
    return True
def linear(edges):
    seen=set()
    for e in edges:
        for p in itertools.combinations(sorted(e),2):
            if p in seen: return False
            seen.add(p)
    return True
def no3reg(edges):
    # iteratively remove edges containing a vertex of degree<3; 3-regular sub exists iff nonempty core where all deg==3?? 
    # core: repeatedly delete edges at vertices of degree <3. Remaining: all degrees>=3. Not exactly 3-regular test.
    E=set(map(frozenset,edges))
    while True:
        d={}
        for e in E:
            for v in e: d[v]=d.get(v,0)+1
        bad=[e for e in E if any(d[v]<3 for v in e)]
        if not bad: break
        E-=set(bad)
    return E  # empty => no 3-reg (sufficient)
