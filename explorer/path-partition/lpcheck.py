import numpy as np, sys
from scipy.optimize import linprog
from pp import *
def lp_feasible(sizes,ic,S,tris=TRIS):
    var=[(i,X) for i,j in enumerate(S) for X in tris[j][1]]
    Aeq=[];beq=[];Aub=[];bub=[]
    for X in range(len(sizes)):
        row=[1 if v[1]==X else 0 for v in var]
        if any(row): Aeq.append(row); beq.append(sizes[X])
        elif sizes[X]>0: return False
    for i,j in enumerate(S):
        c=tris[j][0]
        for X in tris[j][1]:
            if ic[X]==c: continue
            Aub.append([(2 if v==(i,X) else 0)-(1 if v[0]==i else 0) for v in var]); bub.append(1)
    r=linprog(np.zeros(len(var)),A_ub=np.array(Aub) if Aub else None,b_ub=bub or None,A_eq=np.array(Aeq),b_eq=beq,bounds=(0,None),method='highs')
    return r.status==0
if __name__=='__main__':
    sizes=eval(sys.argv[1]); ic=eval(sys.argv[2])
    print('ILP feasible sel:',check(sizes,ic))
    print('LP feasible sels:',[S for S in SEL4 if lp_feasible(sizes,ic,S)])
