"""Linear 3-graphs (no sparsity, no F7 condition) that satisfy A' hereditarily (every sub-edge-set has 9 tau <= 3n+m).
Does WA' hold for all of them?"""
import sys, itertools, collections, time
from lib import tau, has_q8, has_f7
from gen import inv2, norm
from wa import wa_test
NMAX=int(sys.argv[1])
def comps(E):
    E=list(E); out=[]
    while E:
        c=[E.pop()]; V=set(c[0]); ch=True
        while ch:
            ch=False
            for e in E[:]:
                if V&set(e): c.append(e); V|=set(e); E.remove(e); ch=True
        out.append(tuple(c))
    return out
good=set(); level=[(3,((0,1,2),))]; good.add(inv2(3,((0,1,2),)))
allc=list(level); seen=set(good); nbad=0; st=collections.Counter(); t0=time.time()
while level:
    nxt=[]
    for n,E in level:
        pairs={p for e in E for p in itertools.combinations(e,2)}
        cands=set()
        for k in (1,2,3):
            if n+3-k>NMAX: continue
            for old in itertools.combinations(range(n),k):
                cands.add(tuple(sorted(old+tuple(range(n,n+3-k)))))
        for f in cands:
            if any(p in pairs for p in itertools.combinations(f,2)): continue
            n2,E2=norm(E+(f,)); key=inv2(n2,E2)
            if key in seen: continue
            seen.add(key)
            t=tau(n2,E2)
            if 9*t>3*n2+len(E2): continue
            ok=True
            for e in E2:
                for c in comps([g for g in E2 if g!=e]):
                    nc,Ec=norm(c)
                    if inv2(nc,Ec) not in good: ok=False;break
                if not ok: break
            if not ok: continue
            good.add(key); nxt.append((n2,E2))
    level=nxt; allc+=nxt
    print('edges',len(level[0][1]) if level else '-',len(level),time.time()-t0,file=sys.stderr,flush=True)
for n,E in allc:
    m=len(E)
    # is it in class C?
    inC = not has_f7(n,E)
    # sparsity brute force only for small n
    sp=True
    for r in range(2,(n if n<=10 else 0)+1):
        for S in itertools.combinations(range(n),r):
            Ss=set(S)
            if sum(1 for e in E if set(e)<=Ss)>r-2: sp=False;break
        if not sp: break
    ok,k,cert=wa_test(n,E)
    st[(n,'sparse' if sp else 'dense','F7free' if inC else 'F7',ok)]+=1
    if ok is not True:
        nbad+=1
        if nbad<=6: t=tau(n,E); print('WA FAIL but hereditary A:',n,m,'tau',t,'slack',3*n+m-9*t,'sparse',sp,E,cert,flush=True)
for k,v in sorted(st.items(),key=str): print(k,v)
print('time',time.time()-t0)
