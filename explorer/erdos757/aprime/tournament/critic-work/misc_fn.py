import gzip, sys, time, collections, itertools, random
from fractions import Fraction as Fr
from clib import *
from slice import delta
NT=(__import__('os').path.dirname(__import__('os').path.abspath(__file__))+'/../../../tight/results/near_tight_classes.log.gz')
def classes(lo,hi):
    for line in gzip.open(NT,'rt'):
        if not line.startswith('CLASS'): continue
        head,rest=line.split(')',1); cell=tuple(int(x) for x in head.split('(')[1].split(','))
        if not lo<=cell[0]<=hi: continue
        E=[tuple(int(x) for x in t.split('.')) for t in rest.split() if '.' in t]
        if has_q8(E) or has_f7(E): continue
        yield cell,E
def nullspace3(n,E):
    rows=[[1 if v in e else 0 for v in range(n)] for e in E]; piv=[]; r=0
    for col in range(n):
        p=next((i for i in range(r,len(rows)) if rows[i][col]%3),None)
        if p is None: continue
        rows[r],rows[p]=rows[p],rows[r]; inv=1 if rows[r][col]%3==1 else 2
        rows[r]=[(x*inv)%3 for x in rows[r]]
        for i in range(len(rows)):
            if i!=r and rows[i][col]%3: f=rows[i][col]; rows[i]=[(a-f*b)%3 for a,b in zip(rows[i],rows[r])]
        piv.append(col); r+=1
    free=[c for c in range(n) if c not in piv]
    sols=[]
    for vals in itertools.product(range(3),repeat=len(free)):
        x=[0]*n
        for c,v in zip(free,vals): x[c]=v
        for i,pc in enumerate(piv): x[pc]=(-sum(rows[i][c]*x[c] for c in free))%3
        sols.append(x)
    return r,sols
