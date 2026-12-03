import collections, sys, time, random
from tk import *
def tau_rec(masks):
    best=[len(masks)+1]
    def rec(S,size):
        if size>=best[0]: return
        for mm in masks:
            if not mm&S:
                x=mm
                while x:
                    b=x&-x; x^=b
                    rec(S|b,size+1)
                return
        best[0]=size
    rec(0,0)
    return best[0]
def completions(n,E,limit,rng):
    deg=[sum(v in e for e in E) for v in range(n)]
    if max(deg)>3: return
    need=[3-d for d in deg]
    pairs=set()
    for e in E:
        for p in comb(sorted(e),2): pairs.add(p)
    out=[0]
    def rec(need,pairs,F):
        if out[0]>=limit: return
        v=next((u for u in range(n) if need[u]>0),None)
        if v is None:
            out[0]+=1; yield list(F); return
        cand=[u for u in range(n) if u!=v and need[u]>0 and (min(u,v),max(u,v)) not in pairs]
        prs=[(a,b) for a,b in comb(cand,2) if (a,b) not in pairs]
        rng.shuffle(prs)
        for a,b in prs:
            need[v]-=1;need[a]-=1;need[b]-=1
            new={(min(v,a),max(v,a)),(min(v,b),max(v,b)),(a,b)}
            F.append(tuple(sorted((v,a,b))))
            yield from rec(need,pairs|new,F)
            F.pop(); need[v]+=1;need[a]+=1;need[b]+=1
    yield from rec(need,pairs,[])
def connected(n,E):
    par=list(range(n))
    def f(x):
        while par[x]!=x: par[x]=par[par[x]]; x=par[x]
        return x
    for e in E:
        for u in e[1:]: par[f(u)]=f(e[0])
    return len({f(x) for x in range(n)})==1
rng=random.Random(1); st=collections.Counter(); t0=time.time(); viol=[]
maxn=int(sys.argv[1]); minn=int(sys.argv[4]) if len(sys.argv)>4 else 0; per=int(sys.argv[2]); tl=float(sys.argv[3])
for n,m,t,real,q8,E in load():
    if n>maxn or n<minn or q8!='-': continue
    if time.time()-t0>tl: st['TIMEOUT classes skipped']+=1; continue
    got=False
    for F in completions(n,E,per,rng):
        EE=E+F
        if has_f7(EE) or has_q8(EE): st[(n,m,t,'completion has F7/Q8')]+=1; continue
        got=True
        tp=tau_rec([bits(e) for e in EE])
        ok=9*tp<=4*n
        st[(n,m,t,'cubic completion tau',tp,'9tau<=4n',ok)]+=1
        if not ok and len(viol)<5: viol.append((n,EE,tp))
    if not got: st[(n,m,t,'no F7/Q8-free cubic completion (or Delta>3)')]+=1
for k in sorted(st,key=str): print(k,st[k])
print('violations:',viol)
