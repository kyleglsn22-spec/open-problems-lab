"""Floating slack FS: for connected non-block H in Q and every vertex v, is b - (lam)e_v in conv(transversals)+R_+ ? lam = 1/9."""
import sys, collections, time, pickle
from lib import near_tight, has_q8, tau
from wa import wa_test
LAM=1/9
def fs(n,E):
    bad=[]
    for v in range(n):
        ok,k,cert=wa_test(n,E,bfun=lambda u,d:(1/3+d/27)-(LAM if u==v else 0))
        if ok is not True: bad.append(v)
    return bad
if __name__=='__main__':
    src=sys.argv[1]; lim=int(sys.argv[2]) if len(sys.argv)>2 else 10**9
    if src.endswith('.pkl'): items=[((n,len(E),tau(n,E)),'',list(E)) for n,E in pickle.load(open(src,'rb'))]
    else: items=[(c,f,E) for c,f,E in near_tight() if c[0]<=int(src)]
    st=collections.Counter(); cnt=collections.Counter(); nf=0; t0=time.time()
    for cell,flag,E in items:
        n,m,t=cell; s=3*n+m-9*t
        if s==0: continue
        cnt[cell]+=1
        if cnt[cell]>lim: continue
        if has_q8(n,E): continue
        bad=fs(n,E)
        st[(n,'slack',min(s,9),'FS ok' if not bad else 'FS FAIL')]+=1
        if bad and nf<8:
            nf+=1; deg=collections.Counter(x for e in E for x in e)
            print('FS FAIL',cell,'slack',s,E,'bad v',bad,'deg',[deg[v] for v in bad],flush=True)
    for k,v in sorted(st.items(),key=str): print(k,v)
    print('time',time.time()-t0)
