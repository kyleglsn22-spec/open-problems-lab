import random
rng=random.Random(1); bad=0
for t in range(3000):
    k=rng.randint(1,3); sizes=[rng.randint(0,6) for _ in range(k)]; cl=[rng.random()<0.4 for _ in range(k)]
    part=[i for i in range(k) for _ in range(sizes[i])]; n=len(part)
    if n==0: continue
    adj=lambda u,v: part[u]!=part[v] or cl[part[u]]
    N=1<<n; end=[0]*N
    for v in range(n): end[1<<v]=1<<v
    for m in range(1,N):
        e=end[m]
        for v in range(n):
            if e>>v&1:
                for u in range(n):
                    if not m>>u&1 and adj(u,v): end[m|1<<u]|=1<<u
    a=end[N-1]!=0
    b=all(cl[i] or 2*sizes[i]-n<=1 for i in range(k))
    if a!=b: bad+=1; print(sizes,cl,a,b)
print('bad',bad)
