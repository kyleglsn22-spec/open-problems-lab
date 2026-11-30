import itertools
from affine import PAT
q=8
def mul(u,v):
    r=0
    for i in range(3):
        if (v>>i)&1: r^=u<<i
    for i in (4,3):
        if (r>>i)&1: r^=0b1011<<(i-3)
    return r
inv={u:v for u in range(1,8) for v in range(1,8) if mul(u,v)==1}
def key(x,y,z):
    if x==y==z: return 'eq'
    if x==y: return 'xy'
    if x==z: return 'xz'
    if y==z: return 'yz'
    return mul(y^x,inv[z^x])  # ratio in F8\{0,1}
keys=['eq','xy','xz','yz',2,3,4,5,6,7]
P=list(itertools.combinations(range(8),2))
boxes=set()
for (x1,x2) in P:
  for (y1,y2) in P:
    for (z1,z2) in P:
      boxes.add(tuple(keys.index(key(x,y,z)) for x in (x1,x2) for y in (y1,y2) for z in (z1,z2)))
PS=[tuple(p) for p in PAT]
sols=[]
for bits in itertools.product((0,1),repeat=10):
    if all(tuple(bits[i] for i in b) not in PS for b in boxes): sols.append(bits)
print(len(boxes),'box types; solutions:',len(sols))
for s in sols: print(dict(zip(keys,s)))
