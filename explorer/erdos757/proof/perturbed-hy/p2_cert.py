"""Conservative local check of (P2). L = pendant gadget F (attaching line f) + the three edges at x.
Boundary vertices = vertices of L with edges outside L (f-vertices of gadget degree < 3, inner degree-2 vertices
met by x's edges stay inside L; the new vertices of x's edges). For every way the outside can look (any
identifications, Delta <= 3, linear), the drop of deleting X is at least drop_lb(X) computed below."""
import itertools, sys
F7L=[(0,1,2),(0,3,4),(0,5,6),(1,3,5),(2,4,6)]
A,B,C,P=4009,3990,983,17000
DIV=3   # outside isolated edges: each has >= DIV vertices that lost an incidence (3 if H leafless, 2 by Claim 2)
def gadget(l,a,b):
    E=[frozenset(F7L[i]) for i in range(5) if i!=l]; L=F7L[l]
    E+=[frozenset({7,8,9}),frozenset({8}|(set(L)-{b})),frozenset({9}|(set(L)-{a}))]; return E
MAY=set()   # vertices that may or may not have outside edges (worst case: none, but never counted as dying)
def drop_lb(Ledges, outdeg, X):
    Xs=set(X)
    V=set().union(*Ledges)
    bd={v for v in V if outdeg.get(v,0)>0}|(MAY&V)
    outdeg=dict(outdeg); [outdeg.setdefault(v,0) for v in bd]
    remL=[e for e in Ledges if not e&Xs]
    dmL=len(Ledges)-len(remL)
    degL={v:0 for v in V}
    for e in remL:
        for v in e: degL[v]+=1
    # vertices dying: non-boundary, not in X, no remaining L-edge
    dn=len(Xs)+sum(1 for v in V if v not in Xs and v not in bd and degL[v]==0)
    Lnbr={v:set() for v in V}
    for e in Ledges:
        for u in e: Lnbr[u]|=e-{u}
    Xb=[v for v in Xs if v in bd]
    Rsum=sum(outdeg[v] for v in Xb)
    # max set of X-boundary vertices pairwise not L-adjacent (an outside edge holds at most 3)
    mc=1
    for k in (3,2):
        if any(all(v not in Lnbr[u] for u,v in itertools.combinations(S,2)) for S in itertools.combinations(Xb,k)):
            mc=k; break
    Rlb=-(-Rsum//mc) if Rsum else 0
    # can boundary b (not in X) lose all its outside edges? needs >= outdeg[b] X-boundary vertices not L-adjacent to b
    def may_lose_all(b): return sum(1 for u in Xb if u not in Lnbr[b])>=outdeg[b]
    def may_lose_some(b): return any(u not in Lnbr[b] for u in Xb)
    # isolated L-edges in H-X
    hL=0
    for e in remL:
        if all(degL[v]==1 and (v not in bd or may_lose_all(v)) for v in e): hL+=1
    # isolated outside edges: each of its 3 vertices lost an incidence and has final degree 1
    N=2*Rsum
    for b in bd-Xs:
        lost = (degL[b] < sum(b in e for e in Ledges)) or may_lose_some(b)
        if lost and (degL[b] + outdeg[b] <= 2 or may_lose_some(b)): N+=1
    hO=N//DIV
    return A*dn+B*(dmL+Rlb)-C*(hL+hO)-P*len(Xs)
def best(Ledges,outdeg,kmax=6):
    V=sorted(set().union(*Ledges)); bestv=None
    for k in range(1,kmax+1):
        for X in itertools.combinations(V,k):
            d=drop_lb(Ledges,outdeg,X)
            if bestv is None or d>bestv[0]: bestv=(d,X)
        if bestv[0]>=0 and k>=4: break
    return bestv
if __name__=='__main__':
    worst=None; cnt=0
    degs=[int(t) for t in sys.argv[1].split(',')] if len(sys.argv)>1 else [3]
    for l in ([int(sys.argv[2])] if len(sys.argv)>2 else range(5)):
     for a in F7L[l]:
      for b in F7L[l]:
       if a==b: continue
       G=gadget(l,a,b)
       for f in G:
        if f&{7,8,9}: continue
        dg={v:sum(v in e for e in G) for v in range(10)}
        x=50
        in2=[v for v in range(10) if v not in f and dg[v]==2 and v!=7]
        fb=[v for v in f if dg[v]<3]       # f vertices with room
        slots=in2+fb
        for w in [11]+slots:
         for p in [12]+slots:
          for s in [14]+slots:
            E=list(G)+[frozenset({7,x,w}),frozenset({x,p,13}),frozenset({x,s,15})]
            if any(len(e&g)>1 for e,g in itertools.combinations(E,2)): continue
            D={}
            for e in E:
                for v in e: D[v]=D.get(v,0)+1
            if max(D.values())>3: continue
            news=[v for v in (11,12,13,14,15) if v in D]
            for dd in itertools.product(degs,repeat=len(news)):
                outdeg={v:3-D[v] for v in f}
                for v,d in zip(news,dd): outdeg[v]=d-1
                outdeg={v:k for v,k in outdeg.items() if k>0}
                bv=best(E,outdeg); cnt+=1
                if worst is None or bv[0]<worst[0]:
                    worst=(bv[0],bv[1],(l,a,b,tuple(sorted(f))),(w,p,s),dd); print(worst,flush=True)
    print('configs',cnt,'worst',worst)
