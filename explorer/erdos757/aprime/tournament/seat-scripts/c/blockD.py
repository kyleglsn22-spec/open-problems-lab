import numpy as np, collections, itertools
from lib import near_tight, has_q8
for cell,flag,E in near_tight():
    if cell!=(14,12,6) or has_q8(14,E): continue
    n=14
    Ts=[c for c in itertools.combinations(range(n),6) if all(set(e)&set(c) for e in E)]
    deg=collections.Counter(v for e in E for v in e)
    A=np.zeros((n,len(Ts)))
    for j,T in enumerate(Ts):
        for v in T: A[v,j]=1
    uni=A.mean(axis=1)
    tgt=np.array([(9+deg[v])/27 for v in range(n)])
    rank=np.linalg.matrix_rank(np.vstack([A,np.ones(len(Ts))]))
    exact=sum(1 for T in Ts if sum(deg[v] for v in T)==12)
    print('nT',len(Ts),'rank',rank,'degs',sorted(deg.values()),'max|uniform-target|',round(float(abs(uni-tgt).max()),4),'#exact-cover T',exact,
          'degsum dist',sorted(collections.Counter(sum(deg[v] for v in T) for T in Ts).items()))
