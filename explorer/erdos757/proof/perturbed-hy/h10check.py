import itertools
F7L=[(0,1,2),(0,3,4),(0,5,6),(1,3,5),(2,4,6)]
def gadget(l,a,b):
    E=[frozenset(F7L[i]) for i in range(5) if i!=l]
    L=F7L[l]
    E+= [frozenset({7,8,9}), frozenset({8}|(set(L)-{b})), frozenset({9}|(set(L)-{a}))]
    return E
def tau(E,V):
    for t in range(len(V)+1):
        for T in itertools.combinations(V,t):
            if all(set(T)&e for e in E): return t
res=[]
for l in range(5):
  for a in F7L[l]:
    for b in F7L[l]:
      if a==b: continue
      E=gadget(l,a,b); V=range(10)
      deg={v:sum(v in e for e in E) for v in V}
      assert deg[7]==1 and tau(E,V)==4 and len(E)==7
      e=frozenset({7,8,9})
      for f in E:
        if f & {7,8,9}: continue
        rest=[g for g in E if g!=f and g!=e]
        # 2 vertices covering rest?
        two=any(all(set(T)&g for g in rest) for T in itertools.combinations(V,2))
        # min inner (outside f) vertices to cover E\{f}
        inner=[v for v in V if v not in f]
        c0=None
        for t in range(8):
            if any(all(set(T)&g for g in E if g!=f) for T in itertools.combinations(inner,t)): c0=t;break
        res.append((l,a,b,tuple(sorted(f)),two,c0))
bad=[r for r in res if not r[4]]
print(len(res),'pairs (gadget,f); without 2-cover of F-{f,e}:',len(bad))
for r in bad: print(r)
print('inner cover sizes', sorted(set(r[5] for r in res)))
