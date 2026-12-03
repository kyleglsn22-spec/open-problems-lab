import numpy as np, sys, collections
from lib import *
def nnls(A,b,iters=None,tol=1e-10):
    m,n=A.shape; x=np.zeros(n); P=np.zeros(n,bool); w=A.T@(b-A@x)
    it=0; iters=iters or 30*n
    while (~P).any() and w[~P].max()>tol and it<iters:
        it+=1
        j=np.argmax(np.where(~P,w,-np.inf)); P[j]=True
        while True:
            s=np.zeros(n); s[P]=np.linalg.lstsq(A[:,P],b,rcond=None)[0]
            if s[P].min()>0: break
            mask=P&(s<=0)
            alpha=(x[mask]/(x[mask]-s[mask])).min()
            x=x+alpha*(s-x); P&=x>1e-12; x[~P]=0
        x=s; w=A.T@(b-A@x)
    return x, np.linalg.norm(A@x-b)
def transversals(n,E,size):
    out=[]
    def rec(edges,T,forb):
        if len(T)>size: return
        if not edges:
            # pad? only exact covers of size<=size; record minimal sets, pad later
            out.append(frozenset(T)); return
        e=edges[0]
        f2=set(forb)
        for v in e:
            if v in f2: continue
            rec([f for f in edges if v not in f],T|{v},f2)
            f2.add(v)
    rec([tuple(e) for e in E],frozenset(),set())
    return out
def marginal_test(n,E,t,flex=False):
    """feasibility of distribution over transversals of size t (min) with marginal p_v = 1/3 + d(v)/27 (or flex split); only valid check when slack 0 (equality). For slack>0 use <= via slack vars."""
    deg=collections.Counter(v for e in E for v in e)
    Ts=[T for T in transversals(n,E,t)]
    Ts=list(set(Ts))
    cols=[]
    for T in Ts:
        c=np.zeros(n+1+ (len(E) if flex else 0)); 
        for v in T: c[v]=1
        c[n]=1; cols.append(c)
    # slack vars for <= : -s_v
    rows=n+1+(len(E) if flex else 0)
    for v in range(n):
        c=np.zeros(rows); c[v]=1; cols.append(c)   # p_v + s_v = bound
    b=np.zeros(rows); b[n]=1
    if not flex:
        for v in range(n): b[v]=1/3+deg[v]/27
    else:
        for v in range(n): b[v]=1/3
        for i,e in enumerate(E):
            for v in e:
                c=np.zeros(rows); c[v]=-1; c[n+1+i]=1; cols.append(c)
            b[n+1+i]=1/9
    A=np.array(cols).T
    x,res=nnls(A,b)
    return res,len(Ts)
if __name__=='__main__':
    for cell,flag,E in near_tight():
        n,m,t=cell
        if n>int(sys.argv[1]): continue
        if has_q8(n,E): continue
        r1,k=marginal_test(n,E,t+int(sys.argv[2]))
        r2,_=marginal_test(n,E,t+int(sys.argv[2]),flex=True)
        print(cell,flag,'nT',k,'uniform res %.2e flex res %.2e'%(r1,r2),flush=True)
