import itertools, json, sys
sys.path.insert(0,'.')
from chk2 import gadget
reps=[(0,0,1,(0,3,4)),(0,0,1,(1,3,5)),(0,0,1,(2,4,6)),(0,1,2,(0,3,4)),(0,1,2,(1,3,5)),(3,1,3,(0,1,2)),(3,1,3,(0,5,6)),(3,1,3,(2,4,6))]
def m(S): return sum(1<<i for i in S)
def pc(n,x): return bin(x & ((1<<n)-1)).count('1')
def bAll(l):
    r=0
    for e in l: r|=e
    return r
def disj(n,a,b): return (a&b&((1<<n)-1))==0
def checkB(n,L,s0,s1,s2,out,pos,Q,X):
    F=(1<<n)-1; S=[s0,s1,s2]
    survL=[e for e in L if disj(n,e,X)]; hitL=[e for e in L if not disj(n,e,X)]
    survS=[t for t in S if disj(n,t,X)]; hitS=[t for t in S if not disj(n,t,X)]
    known=bAll(L)|bAll(S); sL=bAll(survL); sW=bAll(survS); nX=F^X
    gone=nX&(F^out)&known&(F^sL)&(F^sW)
    iso=[e for e in survL if all(e2==e or disj(n,e2,e) for e2 in survL) and disj(n,e,sW)]
    risk=nX&bAll(hitL)&(bAll(iso)|((out|sW)&(F^sL)))
    nb=bAll([t&nX for t in hitS])
    u=sum(max(0,3-pc(n,t)) for t in hitS)
    col=all(not((Q>>i)&1 and (Q>>j)&1 and i!=j) or any((e>>i)&1 and (e>>j)&1 for e in L+S) for i in range(n) for j in range(n))
    return (disj(n,X,F^known) and len(hitL)+len(hitS)!=0 and disj(n,Q,F^(X&pos)) and col and
        51000*pc(n,X)+983*(pc(n,risk|nb)+u) <= 12027*(pc(n,X)+pc(n,gone))+11970*(len(hitL)+len(hitS))+10004*pc(n,Q))
def condB(Lm,a): return (a&128)==0 and pc(10,a)<=2 and all(pc(10,a&e)<=1 for e in Lm)
def subsets(f): return [P for P in range(1024) if P&f==P]
def find(n,L,s0,s1,s2,out,pos):
    labs=[i for i in range(n) if (bAll(L)|s0|s1|s2)>>i&1]
    for k in range(1,6):
        for Xs in itertools.combinations(labs,k):
            X=m(Xs)
            XP=[i for i in Xs if pos>>i&1]
            for kq in range(len(XP),-1,-1):
                for Qs in itertools.combinations(XP,kq):
                    if checkB(n,L,s0,s1,s2,out,pos,m(Qs),X): return m(Qs)*65536+X
    return None
out={'reps':[]}
for r,(l,a,b,f) in enumerate(reps):
    G=gadget(l,a,b); Lm=[m(e) for e in G]; fm=m(f)
    TN=[x for x in range(1024) if condB(Lm,x)]
    fam={}
    for w in ['new']+list(range(7)):
        if w=='new': n=12; s0=m([7,10,11]); wb=1<<11
        else: n=11; s0=m([7,10,w]); wb=0
        rows=[]
        for a1 in TN:
            row=[]
            for a2 in TN:
                s1=1024|a1; s2=1024|a2
                c=find(n,Lm,s0,s1,s2,fm|wb,wb)
                if c is not None: ent=[c]
                else:
                    ent=[]
                    for P in subsets(fm):
                        c2=find(n,Lm,s0,s1,s2,P|wb,P|wb)
                        assert c2 is not None,(r,w,a1,a2,P)
                        ent.append(c2)
                row.append(ent)
            rows.append(row)
        fam[str(w)]=rows
        print(r,w,'done',sum(len(e)>1 for row in rows for e in row),flush=True)
    out['reps'].append({'l':l,'a':a,'b':b,'f':list(f),'Lm':Lm,'fm':fm,'TN':TN,'fam':fam})
json.dump(out,open('tab.json','w'))
