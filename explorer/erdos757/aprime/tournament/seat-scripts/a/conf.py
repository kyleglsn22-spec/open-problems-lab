import re, collections, sys, time
from tk import *
R=(__import__('os').path.dirname(__import__('os').path.abspath(__file__))+'/../../../../aprime/results/casea/')
def load(f):
    out=[]
    for l in open(R+f):
        tr=re.findall(r'\((\d+), (\d+), (\d+)\)',l)
        if len(tr)>=5: out.append([tuple(map(int,t)) for t in tr])
    return out
def tau_rec(masks):
    best=[len(masks)+1]
    def rec(S,size,rem):
        if size>=best[0]: return
        for mm in rem:
            if not mm&S:
                x=mm
                while x:
                    b=x&-x; x^=b
                    rec(S|b,size+1,rem)
                return
        best[0]=size
    # order edges for determinism
    rec(0,0,masks)
    return best[0]
t0=time.time()
for f,k in [('circ20_extremal.txt',2),('circ20_rand_s11.txt',2),('circ29_rand_s12.txt',3)]:
    st=collections.Counter()
    for E in load(f):
        if time.time()-t0>330: st['timeout']+=1; continue
        n=max(max(e) for e in E)+1; deg=[sum(v in e for e in E) for v in range(n)]
        doors=tuple(v for v in range(n) if deg[v]==2)
        assert len(doors)==3
        masks=[bits(e) for e in E]
        t=tau_rec(masks); tp=tau_rec(masks+[bits(doors)])
        lin=linear(E+[doors]); 
        fq=(has_f7(E+[doors]) or has_q8(E+[doors])) if lin else None
        st[('tau',t,'tau(Z+)',tp,'bound floor(4n/9)',4*n//9,'Z+ linear',lin,'Z+ has F7/Q8',fq)]+=1
    print(f)
    for kk in sorted(st,key=str): print('  ',kk,st[kk])
