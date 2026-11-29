import itertools, numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
L='ABCDEFGHI'; ix={c:i for i,c in enumerate(L)}
TRI={1:['ABC','DEF','GHI'],2:['ADG','BEH','CFI'],3:['AEI','BFG','CDH'],4:['AFH','BDI','CEG']}
TRIS=[(c,tuple(ix[x] for x in t)) for c in TRI for t in TRI[c]]
def selections(tris,k,nv):
    out=[]
    for S in itertools.combinations_with_replacement(range(len(tris)),k):
        cov=set()
        for j in S: cov|=set(tris[j][1])
        if len(cov)==nv: out.append(S)
    return out
SEL4=selections(TRIS,4,9)
def feasible(sizes,ic,S,tris=TRIS):
    # variables a[i][t] for i in paths, t in triangle vertices
    var=[];
    for i,j in enumerate(S):
        for X in tris[j][1]: var.append((i,X))
    nv=len(var); A=[];lo=[];hi=[]
    for X in range(len(sizes)):
        row=[1 if v[1]==X else 0 for v in var]
        if any(row): A.append(row); lo.append(sizes[X]); hi.append(sizes[X])
        elif sizes[X]>0: return None
    for i,j in enumerate(S):
        c=tris[j][0]
        for X in tris[j][1]:
            if ic[X]==c: continue
            row=[ (2 if v==(i,X) else 0) - (1 if v[0]==i else 0) for v in var]
            A.append(row); lo.append(-np.inf); hi.append(1)
    r=milp(np.zeros(nv),constraints=LinearConstraint(np.array(A,float),lo,hi),integrality=np.ones(nv),bounds=Bounds(0,np.inf))
    return r.x if r.status==0 else None
def check(sizes,ic,sels=SEL4,tris=TRIS):
    for S in sels:
        x=feasible(sizes,ic,S,tris)
        if x is not None: return S
    return None
if __name__=='__main__':
    sizes=[4,32,17,1,1,4,1,35,23]; ic=[3,2,1,3,3,3,3,3,4]
    print(len(SEL4), check(sizes,ic))
    for X in range(9):
        s=list(sizes); s[X]-=1
        if s[X]>0: print(L[X], check(s,ic))
