import itertools
exec(open('combo.py').read().split('G1=gadget')[0])
F7L_=F7L
worst=None; cnt=0
for l in range(5):
 for a in F7L[l]:
  for b in F7L[l]:
   if a==b: continue
   G=gadget(l,a,b)
   for f in G:
    if f&{7,8,9}: continue
    deg={v:sum(v in e for e in G) for v in range(10)}
    inner=[v for v in range(10) if v not in f]
    in2=[v for v in inner if deg[v]==2 and v!=7]
    # f-vertices: outside edges to fill degree 3 (fresh)
    nf=300; base=list(G)
    for v in f:
        for _ in range(3-deg[v]): base.append(frozenset({v,nf,nf+1})); nf+=2
    x=50
    # choose w in {fresh 11} ∪ in2 (not sharing edge with 7), and up to 2 inner deg-2 vertices on other edges
    def adj(u,v): return any(u in e and v in e for e in G)
    for w in [11]+[v for v in in2 if not adj(v,7)]:
      rest=[v for v in in2 if v!=w]
      for k in range(0,3):
       for hits in itertools.combinations(rest,k):
        # place hits on x's other two edges, one per edge at most per pair-linearity
        e2=[60,61]; e3=[62,63]
        ok=True
        if k>=1: e2=[hits[0],61]
        if k==2:
            if adj(hits[0],hits[1]): e3=[hits[1],63]  # must be on different edges
            else: e3=[hits[1],63]
        E=base+[frozenset({7,x,w}),frozenset({x,*e2}),frozenset({x,*e3})]
        if any(len(p&q)>1 for p,q in itertools.combinations(E,2)): continue
        n2=nf
        for u in {w,*e2,*e3}-set(range(10)):
            for _ in range(2): E.append(frozenset({u,n2,n2+1})); n2+=2
        keep=set(f)|set(range(300,n2))|({w,*e2,*e3}-set(range(10)))
        cand=[v for v in range(10) if v not in f]+[x]+sorted({w,*e2,*e3}-set(range(10)))
        bd=best_del(E,keep,cand,6); cnt+=1
        if worst is None or bd[0]<worst[0]: worst=(bd[0],bd[1],(l,a,b),tuple(sorted(f)),w,hits); print(worst,flush=True)
print('configs',cnt,'worst',worst)
