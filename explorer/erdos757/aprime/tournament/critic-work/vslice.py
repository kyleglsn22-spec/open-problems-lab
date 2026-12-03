from clib import *
from f1 import val
from verify11 import iso_sub, F7, Q8
import collections, itertools, sys
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__))+'/../seat-scripts/b')
E=[(0, 4, 12), (0, 5, 13), (0, 6, 11), (1, 7, 16), (1, 10, 14), (1, 15, 18), (2, 3, 14), (2, 4, 6), (3, 9, 10), (3, 15, 17), (4, 5, 16), (5, 11, 12), (6, 16, 19), (7, 9, 18), (7, 12, 19), (8, 9, 14), (8, 10, 15), (8, 17, 18), (11, 13, 19)]
n=20;k=2
deg=collections.Counter(v for e in E for v in e)
print('n pts',len(deg),'m',len(E),'deg hist',collections.Counter(deg.values()),'doors',[v for v in deg if deg[v]==2])
print('linear',linear(E),'F7 (struct)',has_f7(E),'Q8',has_q8(E),'F7 brute-iso',iso_sub(E,F7),'Q8 brute-iso',iso_sub(E,Q8),'circuit',is_circuit(E),'tau',tau(E),tau_brute(20,E))
# brute sparsity over all proper point subsets
masks=[sum(1<<v for v in e) for e in E]; bad=0
for S in range(1,(1<<20)-1):
    c=bin(S).count('1')
    if c<2: continue
    cnt=0
    for m in masks:
        if m&S==m: cnt+=1
    if cnt>c-2: bad+=1
print('proper subsets violating sparsity:',bad,' whole: m =',len(E),'> n-2 =',n-2)
nb=collections.defaultdict(set)
for e in E:
    for a in e: nb[a]|=set(e)-{a}
D3=[v for v in range(n) if deg[v]==3]
for I in ([4,7,14],[4,11,14]):
    I=set(I); print('I',sorted(I),'indep',all(not nb[a]&I for a in I),'val',val(E,I),'delta',len(I)-val(E,I))
    res=[]
    for x in I:
        J=I-{x}
        for y in D3:
            if y in I or nb[y]&J: continue
            res.append(len(J)+1-val(E,J|{y}))
    print('  deltas after all',len(res),'single swaps:',collections.Counter(res))
try:
    import lib as s3
    print('seat-lib val:',[s3.val(E,I) for I in ([4,7,14],[4,11,14])])
except Exception as ex: print('seat lib not usable:',ex)
