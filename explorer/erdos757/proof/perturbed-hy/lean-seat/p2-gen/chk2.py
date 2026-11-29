import itertools, re, ast, sys
F7L=[(0,1,2),(0,3,4),(0,5,6),(1,3,5),(2,4,6)]
def gadget(l,a,b):
    E=[frozenset(F7L[i]) for i in range(5) if i!=l]; L=F7L[l]
    E+=[frozenset({7,8,9}),frozenset({8}|(set(L)-{b})),frozenset({9}|(set(L)-{a}))]; return E
XV=10
def check(L,out,W,X):
    # W: list of label traces (each includes XV); all of x's edges
    Xs=set(X)
    if not all(any(i in e for e in L) for i in Xs): return None
    surv=[e for e in L if not e&Xs]; hit=[e for e in L if e&Xs]
    if not hit: return None
    Wh=[s for s in W if s&Xs]; Ws=[s for s in W if not s&Xs]
    labs=set().union(*L)|set().union(*W)
    known=lambda i: [e for e in L if i in e]+[s for s in W if i in s]
    gone=[i for i in labs if i not in Xs and i not in out and known(i) and all(e&Xs for e in known(i))]
    wsurv=set().union(*Ws) if Ws else set()
    iso=[e for e in surv if all(not(e&g) for g in surv if g!=e) and not (e&wsurv)]
    risk={i for i in labs if i not in Xs and any(i in e for e in hit) and (any(i in e for e in iso) or ((i in out or i in wsurv) and all(e&Xs for e in L if i in e)))}
    S0=risk|{i for s in Wh for i in s if i not in Xs}
    u=sum(3-len(s) for s in Wh)
    return 12027*(len(Xs)+len(gone))+11970*(len(hit)+len(Wh))-983*(len(S0)+u)-51000*len(Xs)
def best(L,out,W,kmax=5):
    labs=sorted(set().union(*L)); bv=None
    for k in range(1,kmax+1):
        for X in itertools.combinations(labs,k):
            d=check(L,out,W,X)
            if d is not None and (bv is None or d>bv[0]): bv=(d,X)
    return bv
def configs():
    seen=set()
    for line in open('p2_table.txt'):
        m=re.match(r"class=(\d),(\d),(\d),(\(.*?\)) xedges=(\[.*?\]\])",line)
        l,a,b=int(m[1]),int(m[2]),int(m[3]); f=tuple(ast.literal_eval(m[4])); xe=ast.literal_eval(m[5])
        W=frozenset(frozenset(v if v<10 else XV for v in e if v<10 or v==50) for e in xe)
        key=(l,a,b,f,W)
        if key in seen: continue
        seen.add(key); yield key
if __name__=='__main__':
    worst=None; bad=0; n=0
    for key in configs():
        l,a,b,f,W=key; G=gadget(l,a,b); n+=1
        dg={v:sum(v in e for e in G) for v in range(10)}
        out={v for v in f if dg[v]<3}
        bv=best(G,out,list(W))
        if bv[0]<0:
            bad+=1
            if bad<8: print('BAD',key,bv)
        if worst is None or bv[0]<worst[0][0]: worst=(bv,key)
    print('configs',n,'bad',bad,'worst',worst)
