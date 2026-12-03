"""WA'' test: for an assignment phi: E->V (phi(e) in e), b_v = 1/3 + |phi^-1(v)|/9 in conv(transversals)+R_+ ?"""
import numpy as np, sys, collections, time, random, pickle
from lib import near_tight, has_q8, tau
from wa import wa_test
def test_phi(n,E,phi):
    cnt=collections.Counter(phi)
    return wa_test(n,E,bfun=lambda v,d:1/3+cnt[v]/9)
def phis(n,E,rng,k):
    deg=collections.Counter(v for e in E for v in e)
    out=[]
    out.append([min(e,key=lambda v:(deg[v],v)) for e in E])
    out.append([max(e,key=lambda v:(deg[v],v)) for e in E])
    out.append([min(e,key=lambda v:(-deg[v],v)) for e in E])
    for _ in range(k):
        # random order-induced phi (consistent with a weight c): random permutation rank
        r=list(range(n)); rng.shuffle(r)
        out.append([min(e,key=lambda v:r[v]) for e in E])
    return out
if __name__=='__main__':
    rng=random.Random(1); K=int(sys.argv[2]); st=collections.Counter(); nf=0; t0=time.time()
    src=sys.argv[1]
    if src.endswith('.pkl'): items=[((n,len(E),None),'',list(E)) for n,E in pickle.load(open(src,'rb'))]
    else: items=[(c,f,E) for c,f,E in near_tight() if c[0]<=int(src)]
    for cell,flag,E in items:
        n=cell[0]; q8=has_q8(n,E); bad=0
        for phi in phis(n,E,rng,K):
            ok,k,cert=test_phi(n,E,phi)
            if ok is not True:
                bad+=1
                if nf<6:
                    nf+=1; t=tau(n,E); print('FAIL',cell,'tau',t,'slack',3*n+len(E)-9*t,'q8',q8,E,'phi',phi,cert,flush=True)
        st[(cell[:2] if src.endswith('.pkl') else cell,'Q8' if q8 else 'free',bad>0)]+=1
    for k,v in sorted(st.items(),key=str): print(k,v)
    print('time',time.time()-t0)
