import random, sys
from pp0 import check0
def descend0(s,ic,rng):
    s=list(s); improved=True
    while improved:
        improved=False
        moves=[(X,None) for X in range(9)]+[(X,Y) for X in range(9) for Y in range(9) if X!=Y]
        rng.shuffle(moves)
        for X,Y in moves:
            t=list(s)
            if Y is None: t[X]-= max(1,t[X]//4) if rng.random()<0.5 else 1
            else: t[X]-=2; t[Y]+=1
            if min(t)<0: continue
            if check0(t,ic) is None: s=t; improved=True; break
    return s
if __name__=="__main__":
    seed=int(sys.argv[1]); rng=random.Random(seed)
    starts=[([4,17,4,1,1,4,1,22,10],[1,1,2,3,4,2,2,3,4]),([4,17,4,1,1,4,1,10,22],[1,1,2,1,1,3,1,2,3]),([4,8,21,24,1,1,4,1,1],[1,1,2,1,3,2,2,2,4]),([1,22,1,1,8,1,25,4,4],[1,1,1,1,2,3,2,2,3])]
    cur=starts[seed%4]; best=sum(cur[0]); print('start',best,flush=True)
    while True:
        s,ic=list(cur[0]),list(cur[1])
        for _ in range(rng.randint(1,3)):
            if rng.random()<0.3: ic[rng.randrange(9)]=rng.randint(1,4)
            else: s[rng.randrange(9)]+=rng.randint(1,12)
        if check0(s,ic) is not None: continue
        s=descend0(s,ic,rng)
        if sum(s)<=sum(cur[0]) or rng.random()<0.05: cur=(s,ic)
        if sum(s)<best: best=sum(s); print(sum(s),s,ic,flush=True)
