"""Adversary for A'_ext: maximise g = 9tau - (3n + 2m - r) over linear F7/Q8-free 3-graphs on n points (any m)."""
import sys, random, math, time
from itertools import combinations
from clib import *
n=int(sys.argv[1]); seed=int(sys.argv[2]); T=float(sys.argv[3]); mmin=int(sys.argv[4]) if len(sys.argv)>4 else 0
rng=random.Random(seed)
def g(E):
    used=set(v for e in E for v in e)
    return 9*tau(E)-3*len(used)-2*len(E)+rank(E)
def ok(E): return linear(E) and not has_f7(E) and not has_q8(E)
def rand_edge(): return tuple(sorted(rng.sample(range(n),3)))
E=[]
while len(E)<max(mmin,n):
    f=rand_edge()
    if f not in E and ok(E+[f]): E.append(f)
cur=g(E); best=cur; t0=time.time(); it=0; temp=1.5
seen_best=set()
while time.time()-t0<T:
    it+=1
    mv=rng.random(); E2=list(E)
    if mv<0.3 or len(E2)<=mmin:
        E2.append(rand_edge())
    elif mv<0.5 and len(E2)>mmin:
        E2.pop(rng.randrange(len(E2)))
    else:
        i=rng.randrange(len(E2)); e=list(E2[i]); e[rng.randrange(3)]=rng.randrange(n)
        if len(set(e))<3: continue
        E2[i]=tuple(sorted(e))
    if len(set(E2))<len(E2) or not ok(E2): continue
    new=g(E2)
    if new>=cur or rng.random()<math.exp((new-cur)/temp):
        E,cur=E2,new
        if cur>best or (cur==best and cur>=0 and len(seen_best)<3):
            best=max(best,cur)
            key=(len(E),tuple(sorted(E)))
            if key not in seen_best:
                seen_best.add(key)
                print('n',n,'g',cur,'m',len(E),'tau',tau(E),'r',rank(E),sorted(E),flush=True)
        if cur>0: print('*** VIOLATION of A_ext ***',sorted(E),flush=True)
    temp=max(0.4,1.5*(1-(time.time()-t0)/T))
print('done n',n,'seed',seed,'iters',it,'best g',best)
