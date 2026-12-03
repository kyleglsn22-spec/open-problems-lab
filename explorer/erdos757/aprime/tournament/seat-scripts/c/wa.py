"""WA' test: is b_v = 1/3 + d(v)/27 in conv(transversals) + R_+^n ?  Column generation with NNLS + weighted min transversal."""
import numpy as np, sys, collections, time
from lib import near_tight, has_q8, has_f7
from marg import nnls
def wmin_trans(n,E,w):
    """min weight transversal, weights w>=0 (floats). returns (val,set)"""
    E=[tuple(e) for e in E]
    best=[float('inf'),None]
    def rec(edges,T,val):
        if val>=best[0]-1e-12: return
        if not edges: best[0]=val; best[1]=T; return
        # lower bound: disjoint edges min weights
        used=set(); lb=0.0
        for e in sorted(edges,key=lambda e:-min(w[v] for v in e)):
            if not (set(e)&used): used|=set(e); lb+=min(w[v] for v in e)
        if val+lb>=best[0]-1e-12: return
        deg={}
        for e in edges:
            for v in e: deg[v]=deg.get(v,0)+1
        e=max(edges,key=lambda e:min(w[v] for v in e))
        excl=[]
        for v in sorted(e,key=lambda v:(w[v]/deg[v])):
            rec([f for f in edges if v not in f],T|{v},val+w[v])
    rec(E,frozenset(),0.0)
    return best
def wa_test(n,E,bfun=None,maxit=400):
    deg=collections.Counter(v for e in E for v in e)
    b=np.zeros(n+1)
    for v in range(n): b[v]=(1/3+deg[v]/27) if bfun is None else bfun(v,deg[v])
    b[n]=1
    BIG=1.0
    cols=[]
    for v in range(n):
        c=np.zeros(n+1); c[v]=1; cols.append(c)
    Ts=set()
    def addT(T):
        if T in Ts: return False
        Ts.add(T); c=np.zeros(n+1)
        for v in T: c[v]=1
        c[n]=BIG; cols.append(c); return True
    addT(wmin_trans(n,E,[1.0]*n)[1])
    for it in range(maxit):
        A=np.array(cols).T
        x,res=nnls(A,b)
        if res<1e-9: return True,len(Ts),None
        r=A@x-b
        w=[max(r[v],0.0) for v in range(n)]
        val,T=wmin_trans(n,E,w)
        if val+r[n]*BIG >= -1e-9 or not addT(T):
            # certificate: weights w with min_T w(T) > sum w b
            return False,len(Ts),(w,val,float(np.dot(w,b[:n])))
    return None,len(Ts),None
if __name__=='__main__':
    nmax=int(sys.argv[1]); nmin=int(sys.argv[2]) if len(sys.argv)>2 else 0
    lim=int(sys.argv[3]) if len(sys.argv)>3 else 10**9
    st=collections.Counter(); t0=time.time(); cnt=collections.Counter()
    for cell,flag,E in near_tight():
        n,m,t=cell
        if n>nmax or n<nmin: continue
        cnt[cell]+=1
        if cnt[cell]>lim: continue
        q8=has_q8(n,E)
        ok,k,cert=wa_test(n,E)
        st[(cell,'Q8' if q8 else 'q8free',ok)]+=1
        if ok is not True and not q8:
            print('WA FAIL',cell,flag,E,cert,flush=True)
    for k,v in sorted(st.items(),key=str): print(k,v)
    print('time',time.time()-t0)
