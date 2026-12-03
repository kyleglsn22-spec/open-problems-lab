from lib import *
from fractions import Fraction
from math import gcd
import itertools
def det(M):
    M=[[Fraction(x) for x in r] for r in M]; n=len(M); d=Fraction(1)
    for c in range(n):
        p=next((i for i in range(c,n) if M[i][c]!=0),None)
        if p is None: return 0
        if p!=c: M[c],M[p]=M[p],M[c]; d=-d
        d*=M[c][c]
        for i in range(c+1,n):
            f=M[i][c]/M[c][c]
            if f: M[i]=[a-f*b for a,b in zip(M[i],M[c])]
    return int(d)
B=block_edges()
for name,E in B.items():
    A=[[1 if v in e else 0 for v in range(14)] for e in E]
    g=0; dets=[]
    for cols in itertools.combinations(range(14),12):
        d=det([[r[c] for c in cols] for r in A]); g=gcd(g,abs(d)); dets.append(abs(d))
    print(name,'gcd of maximal minors',g,'distinct |minors|',sorted(set(dets))[:12])
