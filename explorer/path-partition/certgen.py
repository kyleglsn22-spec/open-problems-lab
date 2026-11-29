import itertools, numpy as np, sys, json
from fractions import Fraction
from scipy.optimize import linprog
from pp import TRIS
# data (0-based colours)
TRI=[(c-1,t) for c,t in TRIS]          # index 0..11 ; 12 = empty
IC=[0,0,1,2,3,1,1,2,3]; S0=[4,17,4,1,1,4,1,22,10]; CW=[0,1,0,0,0,0,0,1,0]; CE=[0,1,0,0,0,0,0,0,0]
def mem(t,X): return t<12 and X in TRI[t][1]
def tcol(t): return TRI[t][0] if t<12 else 0
def comps(k,s):
    if k==0: return [[]] if s==0 else []
    return [[a]+r for a in range(s+1) for r in comps(k-1,s-a)]
VARS=[('b',t,X) for t in range(13) for X in range(9)]+[('w',),('e',)]
VI={v:i for i,v in enumerate(VARS)}
def forced(m,v): return v[0]=='b' and ((not mem(v[1],v[2])) or m[v[1]]==0)
def rows(m):
    R=[]
    for X in range(9):
        c=np.zeros(len(VARS)); 
        for t in range(13): c[VI[('b',t,X)]]=1
        c[VI[('w',)]]=-CW[X]; c[VI[('e',)]]=-CE[X]
        R.append((('le',X),c,S0[X])); R.append((('ge',X),-c,-S0[X]))
    c=np.zeros(len(VARS)); c[VI[('e',)]]=1; R.append((('eone',),c,1))
    for t in range(13):
        for X in range(9):
            if mem(t,X) and IC[X]!=tcol(t):
                c=np.zeros(len(VARS))
                for Y in range(9): c[VI[('b',t,Y)]]-=1
                c[VI[('b',t,X)]]+=2; R.append((('path',t,X),c,m[t]))
    return R
def cert(m):
    R=rows(m); A=np.array([r[1] for r in R]); b=np.array([r[2] for r in R],float)
    # y>=0, A^T y >= 0, b.y <= -1 ; minimize sum y (sparsity-ish)
    keep=[j for j in range(A.shape[1]) if not forced(m,VARS[j])]
    AT=A.T[keep]
    res=linprog(np.ones(len(R)),A_ub=np.vstack([-AT,b[None,:]]),b_ub=np.concatenate([np.zeros(len(keep)),[-1]]),bounds=(0,None),method='highs')
    if res.status!=0: return None
    y=[Fraction(v).limit_denominator(1000) for v in res.x]
    from math import lcm
    L=1
    for v in y: L=lcm(L,v.denominator)
    yi=[int(v*L) for v in y]
    # exact verify
    for j in range(A.shape[1]):
        if forced(m,VARS[j]): continue
        if sum(yi[i]*int(A[i,j]) for i in range(len(R)) if yi[i])<0: return 'BAD'
    if sum(yi[i]*R[i][2] for i in range(len(R)) if yi[i])>=0: return 'BAD'
    return [(R[i][0],yi[i]) for i in range(len(R)) if yi[i]]
if __name__=='__main__':
    C=comps(13,4); print(len(C))
    out=[]; mx=0
    for m in C:
        c=cert(m)
        if c is None or c=='BAD': print('FAIL',m,c); sys.exit(1)
        out.append((m,c)); mx=max(mx,max(y for _,y in c))
    print('all ok; max coeff',mx,'max len',max(len(c) for _,c in out))
    json.dump(out,open('certs.json','w'))
