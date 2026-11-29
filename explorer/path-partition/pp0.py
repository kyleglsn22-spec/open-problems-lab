import itertools, functools
from pp import TRIS, feasible
@functools.lru_cache(None)
def sels_for(support):
    out=[]
    sup=set(support)
    for S in itertools.combinations_with_replacement(range(len(TRIS)),4):
        cov=set()
        for j in S: cov|=set(TRIS[j][1])
        if sup<=cov and all(set(TRIS[j][1])&sup for j in S): out.append(S)
    return out
def check0(sizes,ic):
    sup=tuple(X for X in range(9) if sizes[X]>0)
    for S in sels_for(sup):
        if feasible(sizes,ic,S) is not None: return S
    return None
