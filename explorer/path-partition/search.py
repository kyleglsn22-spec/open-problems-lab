import random, sys
from pp import *
def descend(s,ic,rng):
    s=list(s)
    improved=True
    while improved:
        improved=False
        moves=[(X,None) for X in range(9)]+[(X,Y) for X in range(9) for Y in range(9) if X!=Y]
        rng.shuffle(moves)
        for X,Y in moves:
            t=list(s)
            if Y is None:
                step=max(1,t[X]//4) if rng.random()<0.5 else 1
                t[X]-=step
            else:
                t[X]-=2; t[Y]+=1
            if min(t)<1: continue
            if check(t,ic) is None: s=t; improved=True; break
    return s
if __name__=="__main__":
    seed=int(sys.argv[1]); rng=random.Random(seed)
    cur=([4,32,17,1,1,4,1,35,23],[3,2,1,3,3,3,3,3,4]); best=118
    while True:
        s,ic=list(cur[0]),list(cur[1])
        for _ in range(rng.randint(1,3)):
            if rng.random()<0.3: ic[rng.randrange(9)]=rng.randint(1,4)
            else: s[rng.randrange(9)]+=rng.randint(1,15)
        if check(s,ic) is not None: continue
        s=descend(s,ic,rng)
        if sum(s)<=sum(cur[0]) or rng.random()<0.05:
            cur=(s,ic)
        if sum(s)<best: best=sum(s); print(sum(s),s,ic,flush=True)
