import random, itertools, sys
import bprelax as bp2
from functools import lru_cache
def build(s,types):
    X=[i for i in range(len(s)) for _ in range(s[i])]
    Y=[f for f in types for _ in range(types[f])]
    nX=len(X); N=nX+len(Y)
    col=[[None]*N for _ in range(N)]
    for a in range(nX):
        for b in range(len(Y)):
            c=Y[b][X[a]]; col[a][nX+b]=col[nX+b][a]=c
    return N,col
def minpaths(N,col,ncol=4):
    # ispath[mask]: mask spans a monochromatic path
    full=1<<N; ok=[False]*full
    for c in range(ncol):
        reach=[0]*full  # bitset of endpoints
        for v in range(N): reach[1<<v]|=1<<v
        for mask in range(1,full):
            r=reach[mask]
            if not r: continue
            ok[mask]=True
            for v in range(N):
                if r>>v&1:
                    for u in range(N):
                        if not mask>>u&1 and col[v][u]==c: reach[mask|1<<u]|=1<<u
    INF=99; best=[INF]*full; best[0]=0
    for mask in range(1,full):
        low=mask&-mask; sub=mask
        while sub:
            if sub&low and ok[sub] and best[mask^sub]+1<best[mask]: best[mask]=best[mask^sub]+1
            sub=(sub-1)&mask
    return best[full-1]
random.seed(int(sys.argv[1]))
cnt=0
for trial in range(int(sys.argv[2])):
    m=random.randint(1,3); n=random.randint(2,6)
    s=[0]*m
    for _ in range(n): s[random.randrange(m)]+=1
    types={}
    for _ in range(n):
        f=tuple(random.randrange(4) for _ in range(m)); types[f]=types.get(f,0)+1
    N,col=build(s,types); mp=minpaths(N,col)
    comps,bic=bp2.components(m,types)
    k=next(k for k in range(1,20) if bp2.partitionable(s,types,k))
    if bic: assert k==mp,(s,types,k,mp)
    else: assert k<=mp
    cnt+=bic
print('ok',cnt,'biclique instances matched')
