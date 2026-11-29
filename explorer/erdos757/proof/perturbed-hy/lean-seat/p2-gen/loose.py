import itertools, json, sys
from chk3 import gadget, check, best, XV
reps=[(0,0,1,(0,3,4)),(0,0,1,(1,3,5)),(0,0,1,(2,4,6)),(0,1,2,(0,3,4)),(0,1,2,(1,3,5)),(3,1,3,(0,1,2)),(3,1,3,(0,5,6)),(3,1,3,(2,4,6))]
mode=sys.argv[1]  # 'loose' = no pair conditions
tot=0; bad=0; fails=[]
for (l,a,b,f) in reps:
    G=gadget(l,a,b); dg={v:sum(v in e for e in G) for v in range(10)}
    slots=[v for v in range(10) if v!=7 and dg[v]<=2]
    TN=[frozenset(A) for k in range(3) for A in itertools.combinations(slots,k) if all(len(set(A)&e)<=1 for e in G)]
    froom=[v for v in f if dg[v]<3]
    wopts=['new']+[j for j in slots if j not in (8,9)]
    for w in wopts:
      for A1 in TN:
        for A2 in TN:
          if mode=='strict':
            if A1&A2: continue
            if w!='new' and (w in A1 or w in A2): continue
            D={v:dg[v]+(v in A1)+(v in A2)+(v==w) for v in range(10)}
            if max(D.values())>3: continue
          s0=frozenset({7,10,11}) if w=='new' else frozenset({7,10,w})
          W=[s0,A1|{10},A2|{10}]
          news={11} if w=='new' else set()
          tot+=1
          bv=best(list(G),set(froom)|news,news,W)
          if bv[0]<0:
            ok=True
            for k in range(len(froom)+1):
              for P in itertools.combinations(froom,k):
                bv2=best(list(G),set(P)|news,set(P)|news,W)
                if bv2[0]<0: ok=False
            if not ok: bad+=1; fails.append(((l,a,b,f),w,sorted(A1),sorted(A2)))
    print((l,a,b,f),'TN',len(TN),'tot',tot,'bad',bad,flush=True)
print(fails[:10])
