import random, sys, time, math, collections
import numpy as np
from tk import bits, pc, comb, has_f7, has_q8, linear
def tau_rec(masks):
    best=[len(masks)+1]
    def rec(S,size):
        if size>=best[0]: return
        for mm in masks:
            if not mm&S:
                x=mm
                while x:
                    b=x&-x; x^=b
                    rec(S|b,size+1)
                return
        best[0]=size
    rec(0,0); return best[0]
_size={}
def sizes(n):
    if n not in _size:
        s=np.zeros(1<<n,dtype=np.int16)
        for i in range(n):
            b=1<<i; v=s.reshape(-1,2*b); v[:,b:]+=1
        _size[n]=s
    return _size[n]
def sparse_masks(n,masks):
    cnt=np.zeros(1<<n,dtype=np.int16)
    for mm in masks: cnt[mm]+=1
    for i in range(n):
        b=1<<i; v=cnt.reshape(-1,2*b); v[:,b:]+=v[:,:b]
    s=sizes(n)
    return not ((cnt>s-2)&(s>=2)).any()
def rank(n,E):
    I=[]
    for e in E:
        if sparse_masks(n,[bits(x) for x in I+[e]]): I.append(e)
    return len(I)
def val(n,E):
    if not E: return 99
    m=len(E); r=rank(n,E); t=tau_rec([bits(e) for e in E])
    used=len({v for e in E for v in e})
    return 3*used+2*m-r-9*t, (used,m,r,t)
def run(n,seed,tl):
    rng=random.Random(seed); t0=time.time()
    allT=list(comb(range(n),3))
    E=[]
    cur=99; best=(99,None,None); steps=0
    while time.time()-t0<tl:
        steps+=1
        F=list(E)
        if F and (rng.random()<0.4 or len(F)>n+3): F.pop(rng.randrange(len(F)))
        else:
            e=rng.choice(allT)
            if e in F: continue
            F.append(e)
            if not linear(F) or has_f7(F) or has_q8(F): continue
        if len(F)<4: E=F; continue
        v,info=val(n,F)
        if v<=cur or rng.random()<math.exp((cur-v)/1.5):
            E=F; cur=v
            if v<best[0]: best=(v,info,list(F))
    return best,steps
if __name__=='__main__':
    n=int(sys.argv[1]); seed=int(sys.argv[2]); tl=float(sys.argv[3])
    b,steps=run(n,seed,tl)
    print('n',n,'seed',seed,'steps',steps,'min of 3n+2m-r-9tau:',b[0],'(n_used,m,r,tau)',b[1]); print('   ',b[2])
