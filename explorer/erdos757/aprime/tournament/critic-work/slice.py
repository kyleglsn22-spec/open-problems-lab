import sys, ast, itertools, collections, functools, random, time, math
from clib import *
def delta(E,I):
    I=set(I); R=[e for e in E if not set(e)&I]; nR=len(R); adj=[0]*nR
    for i in range(nR):
        for j in range(i+1,nR):
            if set(R[i])&set(R[j]): adj[i]|=1<<j; adj[j]|=1<<i
    memo={}
    def nu(mask):
        if not mask: return 0
        if mask in memo: return memo[mask]
        i=(mask&-mask).bit_length()-1; rest=mask&~(1<<i)
        b=nu(rest); cand=adj[i]&rest
        while cand:
            j=(cand&-cand).bit_length()-1; cand&=cand-1
            b=max(b,1+nu(rest&~(1<<j)))
            if 2*b>=bin(mask).count('1')-1: break
        memo[mask]=b; return b
    return nR-2*nu((1<<nR)-1)
def analyse(n,E,want_stuck=True):
    k=(n-2)//9
    deg=collections.Counter(v for e in E for v in e)
    nb=collections.defaultdict(set)
    for e in E:
        for a in e: nb[a]|=set(e)-{a}
    D3=[v for v in range(n) if deg[v]==3]
    sets=[frozenset(I) for I in itertools.combinations(D3,k+1) if not any(q in nb[p] for p,q in itertools.combinations(I,2))]
    D={I:delta(E,I) for I in sets}
    perfect=sum(1 for d in D.values() if d==0); stuck=[]
    if want_stuck:
        for I,d in D.items():
            if d==0: continue
            ok=False
            for x in I:
                J=I-{x}
                for y in D3:
                    if y in I or nb[y]&J: continue
                    if D[J|{y}]<d: ok=True;break
                if ok: break
            if not ok: stuck.append((sorted(I),d))
    return len(sets),perfect,stuck,collections.Counter(D.values())
if __name__=='__main__':
    mode=sys.argv[1]
    if mode=='file':
        fn,n,part,nparts=sys.argv[2],int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5])
        tot=0; minfrac=1; nstuck=0; dv=collections.Counter(); noperf=0
        for li,line in enumerate(open(fn)):
            if not line.startswith('((') or li%nparts!=part: continue
            E=[tuple(e) for e in ast.literal_eval(line.strip())]
            ns,p,st,dc=analyse(n,E); tot+=1; minfrac=min(minfrac,p/ns); dv.update(dc)
            if p==0: noperf+=1; print('NO PERFECT SLICE SET',E,flush=True)
            if st: nstuck+=len(st); print('STUCK',st[:2],E,flush=True)
        print(fn.split('/')[-1],'part',part,'circuits',tot,'min frac perfect %.3f'%minfrac,'no-perfect circuits',noperf,'stuck sets',nstuck,'delta hist',dict(dv))
    else:
        fn,n,seed,T=sys.argv[2],int(sys.argv[3]),int(sys.argv[4]),float(sys.argv[5])
        rng=random.Random(seed)
        L=[[tuple(e) for e in ast.literal_eval(l.strip())] for l in open(fn) if l.startswith('((')]
        E=rng.choice(L); k=(n-2)//9
        def score(E):
            ns,p,st,dc=analyse(n,E,True); return p/ns,len(st),st
        cur,cs,_=score(E); best=cur; t0=time.time(); it=0; acc=0
        while time.time()-t0<T:
            it+=1
            i,j=rng.sample(range(len(E)),2); e=list(E[i]); f=list(E[j]); a=rng.randrange(3); b=rng.randrange(3)
            e[a],f[b]=f[b],e[a]
            if len(set(e))<3 or len(set(f))<3: continue
            E2=list(E); E2[i]=tuple(sorted(e)); E2[j]=tuple(sorted(f))
            if not linear(E2) or has_f7(E2) or has_q8(E2) or not is_circuit(E2): continue
            new,ns_,st=score(E2)
            if ns_:
                print('STUCK slice set (SLICE-1 violated)',st[:2],'tau',tau(E2),sorted(E2),flush=True)
            if new<=cur or rng.random()<math.exp((cur-new)/0.01):
                E,cur=E2,new; acc+=1
                if cur<best:
                    best=cur; print('frac perfect %.3f'%cur,'tau',tau(E),flush=True)
                    if cur==0: print('NO PERFECT SLICE SET',sorted(E),flush=True)
        print('anneal done n',n,'seed',seed,'iters',it,'accepted',acc,'best frac %.3f'%best)
