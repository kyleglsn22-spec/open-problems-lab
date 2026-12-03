"""Exact (rational) certificate of Fact M: each 14-point block has a probability distribution on MINIMUM transversals with
P(v in T) = (9+d(v))/27 for every point v. NNLS finds a support, then the weights are solved exactly in Fractions."""
import numpy as np, collections, itertools
from fractions import Fraction as F
from lib import near_tight, has_q8
from marg import nnls
def solve_exact(cols,b):
    # cols: list of 0/1 vectors (len r), b: list of Fractions; least-squares-free: Gaussian elimination on overdetermined system
    r=len(b); k=len(cols)
    M=[[F(cols[j][i]) for j in range(k)]+[b[i]] for i in range(r)]
    piv=[]; row=0
    for c in range(k):
        p=next((i for i in range(row,r) if M[i][c]!=0),None)
        if p is None: return None
        M[row],M[p]=M[p],M[row]
        inv=1/M[row][c]; M[row]=[x*inv for x in M[row]]
        for i in range(r):
            if i!=row and M[i][c]!=0:
                f=M[i][c]; M[i]=[x-f*y for x,y in zip(M[i],M[row])]
        piv.append(c); row+=1
    if any(M[i][k]!=0 for i in range(row,r)): return None
    return [M[i][k] for i in range(k)]
idx=0
for cell,flag,E in near_tight():
    if cell!=(14,12,6) or has_q8(14,E): continue
    idx+=1; n=14
    Ts=[c for c in itertools.combinations(range(n),6) if all(set(e)&set(c) for e in E)]
    deg=collections.Counter(v for e in E for v in e)
    A=np.zeros((n+1,len(Ts)))
    for j,T in enumerate(Ts):
        for v in T: A[v,j]=1
        A[n,j]=1
    bf=np.array([(9+deg[v])/27 for v in range(n)]+[1.0])
    x,res=nnls(A,bf)
    S=[j for j in range(len(Ts)) if x[j]>1e-9]
    cols=[[1 if i in Ts[j] else 0 for i in range(n)]+[1] for j in S]
    b=[F(9+deg[v],27) for v in range(n)]+[F(1)]
    sol=solve_exact(cols,b)
    ok= sol is not None and all(s>=0 for s in sol)
    print('block',idx,'support',len(S),'exact ok',ok, 'common denominator', (np.lcm.reduce([s.denominator for s in sol]) if ok else None))
    if idx==1 and ok:
        for j,s in zip(S,sol): print('   ',Ts[j],s)
