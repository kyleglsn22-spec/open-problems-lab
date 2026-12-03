import numpy as np, sys, itertools, json
Z={10:34,11:39,12:45,13:52,14:56,15:61,16:67,17:74,18:81,19:88,20:96,21:105}
def load(path,n):
    s=''.join(ch for ch in open(path).read() if ch in '01')
    return np.array([int(ch) for ch in s[:n**3]]).reshape(n,n,n)
def stats(c):
    n=c.shape[0]
    q=min(r*(r-1)//2+(n-r)*(n-r-1)//2 for r in range(n+1))
    need=n*n*q
    allowed=2*(n*(n-1)//2)*Z[n]
    for ax in range(3):
        a=np.moveaxis(c,ax,2)
        tot=0;mx=0;sizes=[]
        for i in range(n):
            for j in range(i+1,n):
                for g in (0,1):
                    s=int(((a[:,:,i]==g)&(a[:,:,j]==g)).sum());tot+=s;sizes.append(s)
        ones=a.sum(axis=2)
        print(f'n={n} axis{ax}: slot total {tot} (min possible {need}, cap {allowed}); max slot {max(sizes)}/z={Z[n]}; mean slot {np.mean(sizes):.1f}; line ones range {ones.min()}..{ones.max()}')
    print(' density',c.mean())
for path,n in [('../cube12.txt',12),('../cube16.txt',16)]:
    stats(load(path,n))
