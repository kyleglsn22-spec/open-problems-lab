import itertools, re, ast, sys
from chk2 import gadget, XV
def colocal(Q,edges): return all(any(i in e and j in e for e in edges) for i,j in itertools.combinations(Q,2))
def check(L,out,pos,W,X):
    Xs=set(X)
    allE=L+W
    if not all(any(i in e for e in allE) for i in Xs): return None
    surv=[e for e in L if not e&Xs]; hit=[e for e in L if e&Xs]
    Wh=[s for s in W if s&Xs]; Ws=[s for s in W if not s&Xs]
    if not hit and not Wh: return None
    labs=set().union(*L)|set().union(*W)
    known=lambda i: [e for e in allE if i in e]
    gone=[i for i in labs if i not in Xs and i not in out and known(i) and all(e&Xs for e in known(i))]
    wsurv=set().union(*Ws) if Ws else set()
    iso=[e for e in surv if all(not(e&g) for g in surv if g!=e) and not (e&wsurv)]
    risk={i for i in labs if i not in Xs and any(i in e for e in hit) and (any(i in e for e in iso) or ((i in out or i in wsurv) and all(e&Xs for e in L if i in e)))}
    S0=risk|{i for s in Wh for i in s if i not in Xs}
    u=sum(3-len(s) for s in Wh)
    XP=[i for i in Xs if i in pos]
    q=max(k for k in range(len(XP)+1) if any(colocal(Q,allE) for Q in itertools.combinations(XP,k)))
    return 12027*(len(Xs)+len(gone))+11970*(len(hit)+len(Wh))+10004*q-983*(len(S0)+u)-51000*len(Xs)
def best(L,out,pos,W,kmax=5):
    labs=sorted(set().union(*L)|set().union(*W)); bv=None
    for k in range(1,kmax+1):
        for X in itertools.combinations(labs,k):
            d=check(L,out,pos,W,X)
            if d is not None and (bv is None or d>bv[0]): bv=(d,X)
        if bv and bv[0]>=0 and k>=3: break
    return bv
def configs():
    seen=set()
    for line in open('p2_table.txt'):
        m=re.match(r"class=(\d),(\d),(\d),(\(.*?\)) xedges=(\[.*?\]\])",line)
        l,a,b=int(m[1]),int(m[2]),int(m[3]); f=tuple(ast.literal_eval(m[4])); xe=ast.literal_eval(m[5])
        W=frozenset(frozenset(XV if v==50 else v for v in e) for e in xe)
        key=(l,a,b,f,W)
        if key in seen: continue
        seen.add(key); yield key
if __name__=='__main__':
    worst=None; bad=0; n=0; usenew=0
    for key in configs():
        l,a,b,f,W=key; G=gadget(l,a,b); n+=1
        dg={v:sum(v in e for e in G) for v in range(10)}
        news={v for s in W for v in s if v>10}
        out={v for v in f if dg[v]<3}|news
        bv=best(G,out,news,list(W))
        if any(v>10 for v in bv[1]): usenew+=1
        if bv[0]<0:
            bad+=1
            if bad<8: print('BAD',key,bv)
        if worst is None or bv[0]<worst[0][0]: worst=(bv,key)
    print('configs',n,'bad',bad,'usenew',usenew,'worst',worst)
