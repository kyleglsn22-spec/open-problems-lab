import json
from itertools import combinations
exec(open('gen.py').read().split('rows=[];worst=None')[0])
rows=list(configs())
# candidate witnesses: all (Q,X) passing for each config
from collections import defaultdict
groups=defaultdict(list)
for k,l,n,A1,A2,pos,L in rows: groups[(k,l,n)].append((A1,A2,pos,L))
allW={}
for key,cs in groups.items():
    k,l,n=key; V=list(range(n))
    cand={}
    for idx,(A1,A2,pos,L) in enumerate(cs):
        for rr in range(1,6):
            for X in combinations(V,rr):
                Xs=set(X); D=sorted(Xs&pos)
                for qr in range(len(D),-1,-1):
                    Qs=[Q for Q in combinations(D,qr) if colocal(L,Q)]
                    if Qs: break
                for Q in Qs[:1]:
                    m=margin(L,pos,pos,Q,Xs,V)
                    if m is not None and m>=0: cand.setdefault((Q,X),set()).add(idx)
    # greedy cover
    need=set(range(len(cs))); W=[]
    while need:
        best=max(cand.items(),key=lambda t:len(t[1]&need))
        W.append(best[0]); need-=best[1]
    allW[str(key)]=W
    print(key,len(cs),len(W),W)
json.dump(allW,open('W.json','w'))
