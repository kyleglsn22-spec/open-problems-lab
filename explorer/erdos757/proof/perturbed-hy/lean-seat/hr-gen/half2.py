from itertools import combinations
from math import ceil
F7L=[{0,1,2},{0,3,4},{0,5,6},{1,3,5},{2,4,6}]
def configs(k=3):
    for l in range(5):
        S0=F7L[l]; pool=sorted(S0)+[13]
        for A1 in combinations(pool,2):
            for A2 in combinations(pool,2):
                A1s,A2s=set(A1),set(A2); U=A1s|A2s
                if not S0<=U or len(A1s&A2s)>1: continue
                if 13 in U and A1s&A2s: continue
                if l==k and 13 not in U: continue
                L=[set(F7L[j]) for j in range(5) if j!=l]+[{10,11,12},{11}|A1s,{12}|A2s]
                free=set(F7L[7-k])|({13} if 13 in U else set())
                yield l,A1,A2,L,free
def maxindep(S,L):
    S=list(S); best=0
    for r in range(len(S)+1):
        for T in combinations(S,r):
            if all(not any({a,b}<=e for e in L) for a,b in combinations(T,2)): best=max(best,r)
    return best
def check(L,out,X,pos,credit):
    X=set(X)
    hit=[e for e in L if e&X]; surv=[e for e in L if not e&X]
    V=set().union(*L)
    gone=[i for i in V-X if i not in out and all(e&X for e in L if i in e)]
    iso=[e for e in surv if all(not(e&f) for f in surv if f!=e)]
    isov=set().union(*iso) if iso else set()
    S=[i for i in V-X if any(i in e for e in hit) and (i in isov or (i in out and not any(i in e for e in surv)))]
    D=X&set(pos); o=0
    if credit==1 and D: o=1
    if credit==2 and D:
        o=max(r for r in range(1,len(D)+1) for T in combinations(sorted(D),r) if all(any({a,b}<=e for e in L) for a,b in combinations(T,2)))
    return 8018*(len(X)+len(gone))+7980*len(hit)+2*3007*o-34000*len(X)-983*len(S)-2042
import sys
credit = int(sys.argv[1]); mode=sys.argv[2]   # mode: 'pos' (outdeg patterns) or 'worst' (out=free)
fails=[];worst=None
for k in (3,4):
  Mp=F7L[7-k]
  for l,A1,A2,L,free in configs(k):
    V=sorted(set().union(*L))
    pats=[set(p) for r in range(1,len(free)+1) for p in combinations(sorted(free),r) if set(p)&Mp] if mode=='pos' else [free]
    for pos in pats:
        best=max(((check(L,pos,X,pos,credit),X) for rr in range(1,6) for X in combinations(V,rr)),key=lambda t:t[0])
        if best[0]<0: fails.append((k,l,A1,A2,sorted(pos),best))
        if worst is None or best[0]<worst[0]: worst=(best[0],k,l,A1,A2,sorted(pos),best[1])
print("credit",credit,mode,"fails",len(fails),"WORST",worst)
