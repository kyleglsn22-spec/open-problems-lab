import sys
from itertools import combinations
F7L=[{0,1,2},{0,3,4},{0,5,6},{1,3,5},{2,4,6}]
LM=[7,25,97,42,84]
def mask(s): return sum(1<<i for i in s)
def pc(m,n): return bin(m&((1<<n)-1)).count('1')
def subsN(n,m): return [P for P in range(1<<n) if P&m==P]
def hrM(l,a1,a2): return [LM[j] for j in range(5) if j!=l]+[896,a1|256,a2|512]
P_,A_,B_,C_,S_=map(int,sys.argv[1:6]) if len(sys.argv)>5 else (15,4,3,0,2)
def checkA(n,L,out,pos,Q,X):
    F=(1<<n)-1
    L=list(dict.fromkeys(e%(1<<n) for e in L))
    disj=lambda a,b:(a&b&F)==0
    surv=[e for e in L if disj(e,X)]; hit=[e for e in L if not disj(e,X)]
    from functools import reduce
    ball=lambda l:reduce(lambda a,b:a|b,l,0)
    sL=ball(surv); nX=F^X
    gone=nX&(F^out)&ball(L)&(F^sL)
    iso=[e for e in surv if all(e2==e or disj(e2,e) for e2 in surv)]
    risk=nX&ball(hit)&(ball(iso)|(out&(F^sL)))
    col=all(not(Q>>i&1 and Q>>j&1 and i!=j) or any(e>>i&1 and e>>j&1 for e in L) for i in range(n) for j in range(n))
    return disj(X,F^ball(L)) and len(hit)!=0 and disj(Q,F^(X&pos)) and col and \
      2*P_*pc(X,n)+C_*pc(risk,n)+2*S_ <= 2*A_*(pc(X,n)+pc(gone,n))+2*B_*len(hit)+2*(B_-C_)*pc(Q,n)
def find(n,L,p,maxr=5):
    for r in range(1,maxr+1):
        for Xs in combinations(range(n),r):
            X=mask(Xs); D=[i for i in Xs if p>>i&1]
            for qr in range(len(D),-1,-1):
                for Qs in combinations(D,qr):
                    if checkA(n,L,p,p,mask(Qs),X): return (mask(Qs),X)
    return None
nv=fails=0; failed=[]
for n in (10,11):
    for l in range(5):
        lmk=LM[l]|(1024 if n==11 else 0)
        A=subsN(n,lmk)
        for a1 in A:
          for a2 in A:
            F=(1<<n)-1
            if not(pc(a1,n)==2 and pc(a2,n)==2 and (LM[l]&(F^(a1|a2)))==0 and pc(a1&a2,n)<=1): continue
            if n==11 and not ((a1|a2)>>10&1): continue
            if a1>a2: continue  # symmetry v1<->v2
            # labels that may carry outside edges: R vertices except r=0, and t=10
            cand=[i for i in range(1,7)]+([10] if n==11 else [])
            for pr in range(len(cand)+1):
              for ps in combinations(cand,pr):
                p=mask(ps)
                if p & 126 == 0: continue   # R not closed in H3
                nv+=1
                w=find(n,hrM(l,a1,a2),p)
                if w is None: fails+=1; failed.append((n,l,a1,a2,ps))
print('valid',nv,'fails',fails)
for f in failed[:30]: print(f)
