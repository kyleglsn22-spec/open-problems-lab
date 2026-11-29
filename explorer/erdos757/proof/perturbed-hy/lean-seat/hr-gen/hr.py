from itertools import combinations
F7L=[{0,1,2},{0,3,4},{0,5,6},{1,3,5},{2,4,6}]
def check(L,out,X):
    X=set(X)
    hit=[e for e in L if e&X]; surv=[e for e in L if not e&X]
    V=set().union(*L)
    gone=[i for i in V-X if i not in out and all(e&X for e in L if i in e)]
    iso=[e for e in surv if all(not(e&f) for f in surv if f!=e)]
    risk=[i for i in V-X if i in out and any(i in e for e in hit) and not any(i in e for e in surv)]
    return 4009*(len(X)+len(gone))+3990*len(hit)-983*(len(iso)+len(risk))-17000*len(X)-1021
def configs(k=3):
    M=F7L[k]; Mp=F7L[7-k]
    for l in range(5):
        S0=F7L[l]
        pool=sorted(S0)+[13]
        for A1 in combinations(pool,2):
            for A2 in combinations(pool,2):
                A1s,A2s=set(A1),set(A2)
                U=A1s|A2s
                if not S0<=U or len(A1s&A2s)>1: continue
                if 13 in U and A1s&A2s: continue
                if l==k and 13 not in U: continue   # case (b): P0
                L=[set(F7L[j]) for j in range(5) if j!=l]+[{10,11,12},{11}|A1s,{12}|A2s]
                out=set(Mp)|({13} if 13 in U else set())
                yield l,A1,A2,L,out
worst=None
for l,A1,A2,L,out in configs():
    V=sorted(set().union(*L))
    best=max(((check(L,out,X),X) for r in range(1,5) for X in combinations(V,r)),key=lambda t:t[0])
    print(l,A1,A2,best)
    if worst is None or best[0]<worst[0]: worst=(best[0],l,A1,A2,best[1])
print("WORST",worst)

print("=== refined ===")
from math import ceil
def check2(L,out,X):
    X=set(X)
    hit=[e for e in L if e&X]; surv=[e for e in L if not e&X]
    V=set().union(*L)
    gone=[i for i in V-X if i not in out and all(e&X for e in L if i in e)]
    iso=[e for e in surv if all(not(e&f) for f in surv if f!=e)]
    risk=[i for i in V-X if i in out and any(i in e for e in hit) and not any(i in e for e in surv)]
    d=len(X&out)
    return 4009*(len(X)+len(gone))+3990*len(hit)-983*(len(iso)+len(risk))+2024*ceil(d/3)-17000*len(X)-1021
def tau(L):
    V=sorted(set().union(*L))
    for r in range(len(V)+1):
        for T in combinations(V,r):
            if all(e&set(T) for e in L): return r
worst=None; nclosed=0
for k in (3,4):
  for l,A1,A2,L,free in configs(k):
    V=sorted(set().union(*L))
    for r in range(len(free)+1):
      for out in combinations(sorted(free),r):
        out=set(out)
        if not out:
            n=len(V); m=len(L); w=4009*n+3990*m
            mg=w-17000*tau(L)-1021; nclosed+=1
            best=(mg,'closed')
        else:
            best=max(((check2(L,out,X),X) for rr in range(1,5) for X in combinations(V,rr)),key=lambda t:t[0])
        if worst is None or best[0]<worst[0]: worst=(best[0],k,l,A1,A2,out,best[1])
print("closed",nclosed,"WORST",worst)

print("=== refined2 ===")
def maxindep(S,L):
    S=list(S); best=0
    for r in range(len(S)+1):
        for T in combinations(S,r):
            if all(not any({a,b}<=e for e in L) for a,b in combinations(T,2)): best=max(best,r)
    return best
def check3(L,out,X):
    X=set(X)
    hit=[e for e in L if e&X]; surv=[e for e in L if not e&X]
    V=set().union(*L)
    gone=[i for i in V-X if i not in out and all(e&X for e in L if i in e)]
    iso=[e for e in surv if all(not(e&f) for f in surv if f!=e)]
    risk=[i for i in V-X if i in out and any(i in e for e in hit) and not any(i in e for e in surv)]
    D=X&out; c=min(3,maxindep(D,L)) if D else 1
    o=ceil(len(D)/c) if D else 0
    return 4009*(len(X)+len(gone))+3990*len(hit)-983*(len(iso)+len(risk))+2024*o-17000*len(X)-1021
fails=0;worst=None
for k in (3,4):
  for l,A1,A2,L,free in configs(k):
    V=sorted(set().union(*L))
    for r in range(1,len(free)+1):
      for out in combinations(sorted(free),r):
        out=set(out)
        best=max(((check3(L,out,X),X) for rr in range(1,6) for X in combinations(V,rr)),key=lambda t:t[0])
        if best[0]<0: fails+=1
        if worst is None or best[0]<worst[0]: worst=(best[0],k,l,A1,A2,out,best[1])
print("fails",fails,"WORST",worst)

print("=== half rule (Claim 2) ===")
def check4(L,out,X,pos=frozenset()):
    X=set(X)
    hit=[e for e in L if e&X]; surv=[e for e in L if not e&X]
    V=set().union(*L)
    gone=[i for i in V-X if i not in out and all(e&X for e in L if i in e)]
    iso=[e for e in surv if all(not(e&f) for f in surv if f!=e)]
    isov=set().union(*iso) if iso else set()
    S=[i for i in V-X if any(i in e for e in hit) and (i in isov or (i in out and not any(i in e for e in surv)))]
    D=X&set(pos); c=min(3,maxindep(D,L)) if D else 1
    o=ceil(len(D)/c) if D else 0
    return (8018*(len(X)+len(gone))+7980*len(hit)+2*3007*o-34000*len(X)-983*len(S)-2042)//2
fails=0;worst=None
for k in (3,4):
  for l,A1,A2,L,free in configs(k):
    V=sorted(set().union(*L))
    for r in range(0,len(free)+1):
      for pos in combinations(sorted(free),r):
        if not pos:
            mg=4009*len(V)+3990*len(L)-17000*tau(L)-1021; best=(mg,'closed')
        else:
            best=max(((check4(L,set(pos),X,pos),X) for rr in range(1,6) for X in combinations(V,rr)),key=lambda t:t[0])
        if best[0]<0: fails+=1
        if worst is None or best[0]<worst[0]: worst=(best[0],k,l,A1,A2,pos,best[1])
print("fails",fails,"WORST",worst)
