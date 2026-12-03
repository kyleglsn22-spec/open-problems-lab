# Unjoined row-pair / column-pair graphs of the 96 piece and the four 95 pieces of BF-9.
import sys, itertools
sys.path.insert(0,(__import__('os').path.dirname(__import__('os').path.abspath(__file__))+'/../../../stability'))
from pg import pieces, plane
def unj(M):
    n=len(M); return [(i,j) for i in range(n) for j in range(i+1,n) if not any(M[i][c] and M[j][c] for c in range(len(M[0])))]
def shape(E):
    deg={}
    for a,b in E: deg[a]=deg.get(a,0)+1; deg[b]=deg.get(b,0)+1
    return len(E), sorted(deg.values(),reverse=True)
ps,_,_=pieces(4)
pts,idx,lines,_=plane(4)
n=21; P=0; l=next(j for j,L in enumerate(lines) if P in L)
F=[[1 if R in lines[C] else 0 for C in range(n) if C!=l] for R in range(n) if R!=P]
for name,M in [('flag96',F)]+ps:
    T=[list(r) for r in zip(*M)]
    print(name, sum(map(sum,M)), 'rows unjoined', shape(unj(M)), 'cols unjoined', shape(unj(T)))
