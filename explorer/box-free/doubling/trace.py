import sys, itertools
from affine import PAT
PS=set(tuple(p) for p in PAT)
m=int(sys.argv[1]); q=2**m
poly={2:0b111,3:0b1011,4:0b10011}[m]
def mul(u,v):
    r=0
    for i in range(m):
        if (v>>i)&1: r^=u<<i
    for i in range(2*m-2,m-1,-1):
        if (r>>i)&1: r^=poly<<(i-m)
    return r
inv={u:v for u in range(1,q) for v in range(1,q) if mul(u,v)==1}
def tr(u):
    t=0; x=u
    for _ in range(m): t^=x; x=mul(x,x)
    assert t in (0,1); return t
def f(x,y,z):
    if x==y==z: return 0
    if y==z: return 1
    if x==y or x==z: return 0
    return tr(mul(y^x,inv[z^x]))
P=list(itertools.combinations(range(q),2)); bad=0
for (x1,x2) in P:
  for (y1,y2) in P:
    for (z1,z2) in P:
      if tuple(f(x,y,z) for x in (x1,x2) for y in (y1,y2) for z in (z1,z2)) in PS: bad+=1
print('q=%d affine boxes: %d of %d'%(q,bad,len(P)**3))
