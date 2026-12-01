# Pairs-plus-singles formula family on [2k+b]^3 (doubling is b = 0). Usage: python3 pairs_singles.py K B
# Coordinate v<2k is a core value (residue v%k, half [v>=k]); v>=2k is border value t=v-2k.
# Colour = T(type_x,type_y,type_z; residues of the core coordinates) + sum of halves of core coordinates (mod 2).
# So every border slice is itself doubled in the other directions. T is found by SAT.
import sys, itertools, time
from pysat.solvers import Cadical153
k=int(sys.argv[1]); b=int(sys.argv[2]); n=2*k+b
var={}
def lit(x,y,z):
    key=[]; par=0
    for v in (x,y,z):
        if v<2*k: key.append(('c',v%k)); par^=(v>=k)
        else: key.append(('b',v-2*k))
    key=tuple(key)
    if key not in var: var[key]=len(var)+1
    return -var[key] if par else var[key]
cls=set()
P=list(itertools.combinations(range(n),2))
for xs in P:
  for ys in P:
    for zs in P:
      L=[lit(x,y,z) for x in xs for y in ys for z in zs]
      for s in (1,-1):
        c=frozenset(s*l for l in L)
        if not any(-u in c for u in c): cls.add(c)
S=Cadical153(bootstrap_with=[list(c) for c in cls])
t=time.time(); r=S.solve()
print('k',k,'border',b,'n',n,'vars',len(var),'SAT' if r else 'UNSAT',f'{time.time()-t:.1f}s',flush=True)
if r:
    m=set(l for l in S.get_model() if l>0)
    col=[[[int((abs(lit(x,y,z)) in m)^(lit(x,y,z)<0)) for z in range(n)] for y in range(n)] for x in range(n)]
    bad=sum(1 for xs in P for ys in P for zs in P if len(set(col[x][y][z] for x in xs for y in ys for z in zs))==1)
    print('brute-force boxes',bad)
    open(f'cube_pairs{k}_singles{b}.txt','w').write(''.join(str(col[x][y][z]) for x in range(n) for y in range(n) for z in range(n)))
