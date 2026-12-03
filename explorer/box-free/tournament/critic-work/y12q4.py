# q=4: rows full in all six slots with E12 pinned to a plane piece: sample pair-compatibility rate
import random, numpy as np
from pgc import *
from math import comb, factorial as F
P=0; l=next(c for c in range(21) if not INC[P][c])
M=sub(P,l)   # anti-flag piece, rows points
full=[i for i in range(20) if sum(M[i])==5]
def dom(t): return comb(5,t)*F(15)//(F(5-t)**3*F(t)**3)
print('domain sizes by t:',{t:dom(t) for t in range(6)}, 'total %.3g'%sum(dom(t) for t in range(6)))
def rand_cfg(row,t,rng):
    E=[c for c in range(20) if M[row][c]]; O=[c for c in range(20) if not M[row][c]]
    rng.shuffle(E); rng.shuffle(O)
    T=E[:t]; m=lambda S:sum(1<<c for c in S)
    a=5-t
    m101,m011,m000=m(O[:a]),m(O[a:2*a]),m(O[2*a:3*a]); rest=O[3*a:]
    m001,m010,m100=m(rest[:t]),m(rest[t:2*t]),m(rest[2*t:3*t])
    return (m(T)|m101, m(T)|m011, m000|m001, m000|m010, m000|m100)
rng=random.Random(3)
pc=lambda x:bin(x).count('1')
for (t1,t2) in ((2,2),(2,3),(0,5),(1,1)):
    tot=0;hit=0
    for rep in range(40):
        c1=rand_cfg(full[0],t1,rng)
        for _ in range(20000):
            c2=rand_cfg(full[1],t2,rng); tot+=1
            if all(pc(a&b)==1 for a,b in zip(c1,c2)): hit+=1
    print('t1,t2',t1,t2,'compatible fraction',hit/tot,'=> expected compatible row-2 configs ~ %.3g'%(hit/tot*dom(t2)))
