"""Independent check (no library code) of the 21-point slack-1 atom found by joba_k2.py: linearity, leaflessness,
brute-force tau, sparsity on all 2^21 subsets, and no 1- or 2-edge cut.  usage: python3 joba_k2_verify21.py"""
import itertools, numpy as np
E=[(0,1,7),(0,8,9),(1,2,3),(2,7,10),(3,7,11),(4,5,6),(4,12,13),(5,9,13),(5,16,18),(6,8,13),(6,16,20),(7,9,16),(8,11,12),(9,10,12),(10,11,13),(14,15,16),(14,17,18),(15,18,19),(17,19,20)]
n=21; m=len(E)
# linear
assert all(len(set(a)&set(b))<=1 for a,b in itertools.combinations(E,2)), 'not linear'
from collections import Counter
d=Counter(v for e in E for v in e); assert all(d[v]>=2 for v in range(n)), 'leaf'
# tau brute force
def is_tr(S): return all(set(e)&S for e in E)
tau=next(k for k in range(n+1) if any(is_tr(set(S)) for S in itertools.combinations(range(n),k)))
print('n,m,tau',n,m,tau,'slack',3*n+m-9*tau)
# sparsity brute: all subsets
masks=np.array([sum(1<<v for v in e) for e in E],dtype=np.int64)
S=np.arange(1<<n,dtype=np.int64)
cnt=np.zeros(1<<n,dtype=np.int16)
for mk in masks: cnt+=((S & mk)==mk)
pop=np.zeros(1<<n,dtype=np.int16)
for v in range(n): pop+=((S>>v)&1).astype(np.int16)
bad=(cnt>=1)&(cnt>pop-2)
print('sparsity violations:',int(bad.sum()))
# no <=2 edge cut: removing 1 or 2 edges leaves remaining edges connected (via shared points)
def connected(F):
    if not F: return True
    comp={0}; ch=True
    while ch:
        ch=False
        for i in range(len(F)):
            if i not in comp and any(set(F[i])&set(F[j]) for j in comp): comp.add(i); ch=True
    return len(comp)==len(F)
cut=[F for k in (1,2) for F in itertools.combinations(E,k) if not connected([e for e in E if e not in F])]
print('<=2-edge cuts:',len(cut))
