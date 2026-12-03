"""For cubic (or any) F7/Q8-free linear H: search for <=J addable triples (linear, F7/Q8-free after adding) such that
no minimum transversal meets all of them => tau rises by 1.  Report A'_ext slack 3n+2m-r-9tau of result."""
import sys, random, collections, time, pickle
from itertools import combinations
from clib import *
from conf_census import rand_cubic, connected, inv

def all_min_transversals(n,E,t):
    masks=[sum(1<<v for v in e) for e in E]; out=set()
    def rec(unc,k,T):
        if not unc:
            # pad: T has size <=t ; all supersets of size t are transversals too, but min => |T|==t
            if k==t: out.add(T)
            return
        if k==t: return
        # lower bound
        used=0;c=0
        for m in unc:
            if not m&used: used|=m;c+=1
        if k+c>t: return
        e=unc[0]
        for v in range(n):
            if e>>v&1: rec([m for m in unc if not m>>v&1],k+1,T|1<<v)
    rec(masks,0,0); return list(out)

def try_H(n,E,J,report):
    t=tau(E); r=rank(E); s=3*n+2*len(E)-r-9*t
    if s<0: report('BASE VIOLATION',n,E,t,r,s); return s
    # adding j edges (each costs <=2, exactly 2 if saturated): need s+2j-9<0
    jmax=min(J,(8-s)//2) if s<=8 else 0
    if r<n-2: jmax=min(J,8-s)  # crude: edges may cost only 1
    if jmax<=0: return s
    MT=all_min_transversals(n,E,t)
    pairs=set(p for e in E for p in combinations(sorted(e),2))
    cands=[]
    for X in combinations(range(n),3):
        if any(p in pairs for p in combinations(X,2)): continue
        xm=sum(1<<v for v in X)
        kill=frozenset(i for i,T in enumerate(MT) if not T&xm)
        if kill: cands.append((X,kill))
    allT=frozenset(range(len(MT)))
    best=[s]
    def rec(chosen,rem,start,j):
        if not rem:
            E2=E+[c for c in chosen]
            if not linear(E2) or has_f7(E2) or has_q8(E2): return
            t2=tau(E2); r2=rank(E2); s2=3*n+2*len(E2)-r2-9*t2
            if s2<best[0]:
                best[0]=s2
                if s2<0: report('VIOLATION A_ext',n,E2,t2,r2,s2)
            return
        if j==0: return
        # must kill the first remaining transversal
        tgt=min(rem)
        for X,kill in cands:
            if tgt in kill:
                if any(len(set(X)&set(c))>=2 for c in chosen): continue
                rec(chosen+[X],rem-kill,0,j-1)
    rec([],allT,0,jmax)
    return best[0]

if __name__=='__main__':
    v=int(sys.argv[1]); N=int(sys.argv[2]); seed=int(sys.argv[3]); J=int(sys.argv[4]); reg=int(sys.argv[5]) if len(sys.argv)>5 else 3
    rng=random.Random(seed); seen=set(); t0=time.time(); hist=collections.Counter(); T=float(sys.argv[6]) if len(sys.argv)>6 else 500
    def report(*a): print(*a,flush=True)
    for it in range(N):
        if time.time()-t0>T: break
        E=rand_cubic(v,rng,reg)
        if not connected(v,E): continue
        k=inv(v,E)
        if k in seen: continue
        seen.add(k)
        if has_f7(E) or has_q8(E): continue
        b=try_H(v,E,J,report); hist[b]+=1
    print('v',v,'reg',reg,'classes',len(seen),'best ext-slack after additions hist',sorted(hist.items()),'time %.0f'%(time.time()-t0))
