import itertools, sys
from chk3 import gadget, check, best, XV
F7L=[(0,1,2),(0,3,4),(0,5,6),(1,3,5),(2,4,6)]
NEW=20  # unlabeled new vertex marker (distinct numbers 20..)
def placements(G,f):
    dg={v:sum(v in e for e in G) for v in range(10)}
    in2=[v for v in range(10) if v not in f and dg[v]==2 and v!=7]
    fb=[v for v in f if dg[v]<3]; slots=in2+fb
    res=set()
    for w in [11]+slots:
      for p,q in itertools.combinations([21,22]+slots,2):
        for s,t in itertools.combinations([23,24]+slots,2):
          E=list(G)+[frozenset({7,XV,w}),frozenset({XV,p,q}),frozenset({XV,s,t})]
          if any(len(e&g)>1 for e,g in itertools.combinations(E,2)): continue
          D={}
          for e in E:
            for v in e: D[v]=D.get(v,0)+1
          if max(D.values())>3: continue
          W=frozenset([frozenset({7,XV,w}),frozenset(v for v in (XV,p,q) if v<=10),frozenset(v for v in (XV,s,t) if v<=10)])
          # careful: two traces may be equal as sets ({x}); keep multiplicity via tuple
          Wt=(frozenset({7,XV,w}) if True else None, tuple(sorted([tuple(sorted(v for v in (XV,p,q) if v<=10)),tuple(sorted(v for v in (XV,s,t) if v<=10))])))
          res.add(Wt)
    return fb,res
if __name__=='__main__':
    tot=0; bad=0; worst=None; ncfg=0
    for l in range(5):
     for a in F7L[l]:
      for b in F7L[l]:
       if a==b: continue
       G=gadget(l,a,b)
       for f in G:
        if f&{7,8,9}: continue
        fb,res=placements(G,f)
        for (e7,others) in res:
          W=[frozenset(v for v in e7 if v<=11)]+[frozenset(o) for o in others]
          news={11} if 11 in e7 else set()
          ncfg+=1
          bv=best(G,set(fb)|news,news,W); tot+=1
          if bv[0]<0:
            for k in range(len(fb)+1):
              for P in itertools.combinations(fb,k):
                bv2=best(G,set(P)|news,set(P)|news,W); tot+=1
                if bv2[0]<0:
                    bad+=1
                    if bad<6: print('BAD',l,a,b,sorted(f),W,P,bv2,flush=True)
    print('cfgs',ncfg,'checks',tot,'bad',bad)
