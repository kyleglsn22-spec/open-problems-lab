import random, itertools
from pp import *
def selections_k(k): return selections(TRIS,k,9)
def colouring(sizes,ic):
    cls=[]; 
    for X,s in enumerate(sizes): cls+= [X]*s
    n=len(cls); col=[[0]*n for _ in range(n)]
    cmap={}
    for c,t in TRIS:
        for a,b in itertools.combinations(t,2): cmap[(a,b)]=cmap[(b,a)]=c
    for i in range(n):
        for j in range(n):
            if i!=j: col[i][j]= ic[cls[i]] if cls[i]==cls[j] else cmap[(cls[i],cls[j])]
    return n,col
def minpaths(n,col):
    N=1<<n; ham=[False]*N
    for c in (1,2,3,4):
        end=[0]*N  # bitmask of possible end vertices
        for v in range(n): end[1<<v]|=1<<v
        for m in range(1,N):
            e=end[m]
            if not e: continue
            ham[m]=True
            for v in range(n):
                if e>>v&1:
                    for u in range(n):
                        if not m>>u&1 and col[v][u]==c: end[m|1<<u]|=1<<u
    INF=99; best=[INF]*N; best[0]=0
    for m in range(1,N):
        low=m&-m; sub=m
        while sub:
            if sub&low and ham[sub] and best[m^sub]+1<best[m]: best[m]=best[m^sub]+1
            sub=(sub-1)&m
    return best[N-1]
def ilp_min(sizes,ic):
    for k in range(1,6):
        if any(feasible(sizes,ic,S) is not None for S in selections_k(k)): return k
    return 6
if __name__=="__main__":
    rng=random.Random(5); bad=0
    for t in range(300):
        n=rng.randint(9,13); sizes=[1]*9
        for _ in range(n-9): sizes[rng.randrange(9)]+=1
        ic=[rng.randint(1,4) for _ in range(9)]
        N,col=colouring(sizes,ic); a=minpaths(N,col); b=ilp_min(sizes,ic)
        if a!=b: bad+=1; print('MISMATCH',sizes,ic,a,b,flush=True)
    print('done bad',bad)
