from tk import *
from ranks import rank_mod, inc
import collections
c=collections.Counter(); tot=collections.Counter()
for n,m,t,real,q8,E in load():
    M=inc(n,E)
    d3=m-rank_mod(M,3); d2=m-rank_mod(M,2); d5=m-rank_mod(M,5)
    key=(n,m,t,3*n+m-9*t,'Q8free' if q8=='-' else 'Q8')
    tot[key]+=1; c[key+('d3',d3)]+=1; c[key+('d2',d2)]+=1; c[key+('d5',d5)]+=1
for k in sorted(tot):
    print(k,tot[k],' d3:',{d:c[k+('d3',d)] for d in range(4) if c[k+('d3',d)]},' d2:',{d:c[k+('d2',d)] for d in range(4) if c[k+('d2',d)]},' d5:',{d:c[k+('d5',d)] for d in range(4) if c[k+('d5',d)]})
