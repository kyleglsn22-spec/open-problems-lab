# Mirrors Lean LocalCheck exactly. Labels: 0..6 = g, 7 = x, 8 = v1, 9 = v2, 10 = z.
from itertools import combinations
F7L=[{0,1,2},{0,3,4},{0,5,6},{1,3,5},{2,4,6}]
def survL(L,X): return [e for e in L if not e&X]
def hitL(L,X): return [e for e in L if e&X]
def goneL(L,out,X,V): return [i for i in V if i not in X and i not in out and any(i in e for e in L) and all(e&X for e in L if i in e)]
def isoL(L,X):
    s=survL(L,X); return [e for e in s if all(not(e&f) for f in s if f!=e)]
def riskL(L,out,X,V):
    iso=isoL(L,X)
    return [i for i in V if i not in X and any(i in e and e&X for e in L) and
            (any(i in e for e in iso) or (i in out and all(e&X for e in L if i in e)))]
def colocal(L,Q): return all(any(i in e and j in e for e in L) for i in Q for j in Q if i!=j)
def margin(L,out,pos,Q,X,V):
    if not all(any(i in e for e in L) for i in X): return None
    if not hitL(L,X): return None
    if not (set(Q)<=set(X)&set(pos)) or not colocal(L,Q): return None
    return (8018*(len(X)+len(goneL(L,out,X,V)))+7980*len(hitL(L,X))+6014*len(Q)) - (34000*len(X)+983*len(riskL(L,out,X,V))+2042)
def configs():
    for k in (3,4):
        M=F7L[k]; Mp=F7L[7-k]
        for l in range(5):
            S0=F7L[l]
            for usez in (False,True):
                pool=sorted(S0)+([10] if usez else [])
                n=11 if usez else 10
                for A1 in combinations(pool,2):
                    for A2 in combinations(pool,2):
                        A1s,A2s=set(A1),set(A2); U=A1s|A2s
                        if not S0<=U or len(A1s&A2s)>1: continue
                        if usez and 10 not in U: continue
                        if l==k and not usez: continue
                        L=[set(F7L[j]) for j in range(5) if j!=l]+[{7,8,9},{8}|A1s,{9}|A2s]
                        out=set(Mp)|({10} if usez else set())
                        for r in range(1,len(out)+1):
                            for pos in combinations(sorted(out),r):
                                if not set(pos)&Mp: continue
                                yield k,l,n,A1,A2,set(pos),L
rows=[];worst=None
for k,l,n,A1,A2,pos,L in configs():
    V=list(range(n))
    best=None
    for rr in range(1,6):
        for X in combinations(V,rr):
            Xs=set(X)
            D=sorted(Xs&pos)
            # best Q: largest colocal subset of D
            for qr in range(len(D),-1,-1):
                found=None
                for Q in combinations(D,qr):
                    if colocal(L,Q): found=Q; break
                if found is not None: break
            m=margin(L,pos,pos,found,Xs,V)
            if m is not None and (best is None or m>best[0]): best=(m,found,X)
    rows.append((k,l,n,A1,A2,tuple(sorted(pos)),best))
    if worst is None or best[0]<worst[0][0]: worst=(best,k,l,A1,A2,pos)
print(len(rows),"WORST",worst)
import json; json.dump(rows,open('rows.json','w'))
