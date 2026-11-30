import os
# hill-climb over larger Delta<=3 members of C to minimise greedy-implied c = 9 E|G| / (12n-3m)
import sys, random, itertools
from bsearch import sparse_ok, has_f7, linear_ok
from greedy_mc import greedy
def implied(n,E,T,rng):
    o=list(range(n)); s=0
    for _ in range(T): rng.shuffle(o); s+=greedy(n,E,o)
    return 9*s/T/(12*n-3*len(E))
def valid(n,E):
    deg=[0]*n
    for e in E:
        for v in e: deg[v]+=1
    return max(deg)<=3 and linear_ok(E) and len(E)<=n-2 and not has_f7(n,E) and sparse_ok(n,E)
def run(n,seed,iters):
    rng=random.Random(seed)
    E=[]; tries=0
    while len(E)<n-2 and tries<20000:
        tries+=1; t=tuple(sorted(rng.sample(range(n),3)))
        if valid(n,E+[t]): E.append(t)
    cur=implied(n,E,300,rng); best=cur
    for it in range(iters):
        E2=list(E)
        for _ in range(rng.randint(1,3)):
            if E2: E2.pop(rng.randrange(len(E2)))
        for _ in range(rng.randint(1,4)):
            t=tuple(sorted(rng.sample(range(n),3)))
            if valid(n,E2+[t]): E2.append(t)
        v=implied(n,E2,300,rng)
        if v<=cur: E,cur=E2,v
    fin=implied(n,E,3000,rng)
    print(n,seed,"m",len(E),"implied c %.4f"%fin,flush=True)
    return fin,E
if __name__=="__main__":
    for n in map(int,sys.argv[1].split(',')):
        for s in range(int(sys.argv[2])): run(n,s,int(sys.argv[3]))
