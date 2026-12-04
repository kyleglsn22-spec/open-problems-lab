# Independent re-check of Y9 (T95). Exact integers only.
# Side = multiset of rho values (20 entries, ints) with all pairwise |rho_i+rho_j|<=2.
from itertools import product
from fractions import Fraction
N=20
sides=[]
vals=range(-3,4)
def rec(i,rem,cur):
    if i==len(vals):
        if rem==0: sides.append(dict(cur))
        return
    for k in range(rem+1):
        cur[vals[i]]=k; rec(i+1,rem-k,cur)
    del cur[vals[i]]
rec(0,N,{})
good=[]
for c in sides:
    ok=True; vs=[v for v in c if c[v]>0]
    for a in vs:
        for b in vs:
            if a==b and c[a]<2: continue
            if abs(a+b)>2: ok=False
    if not ok: continue
    # pair class counts
    n={0:0,1:0,2:0}; sabs=0
    for a in vs:
        for b in vs:
            if a<b: m=c[a]*c[b]
            elif a==b: m=c[a]*(c[a]-1)//2
            else: continue
            if m: n[abs(a+b)]+=m
    s=sum(v*v*k for v,k in c.items()); d=sum(v*k for v,k in c.items())
    good.append((s,d,n[0],n[1],n[2],tuple(sorted((v,k) for v,k in c.items() if k))))
print("sides with all |pair sum|<=2:",len(good))
# For side with (n0,n1,n2): choose a (#t0 at u=2), b (#t0 at u=4), c (#|t|=1 at u=3).
# sum u = 2a+4b+n1+2c+2n2 ; sum u^2 = 4a+16b+n1+8c+4n2 ; specials = 2b+c+n2
def options(n0,n1,n2,target):
    out={}  # sumsq -> min specials
    for b in range(n0+1):
        for a in range(n0-b+1):
            rest=target-(2*a+4*b+n1+2*n2)
            if rest<0 or rest%2: continue
            cc=rest//2
            if cc>n1: continue
            q=4*a+16*b+n1+8*cc+4*n2; sp=2*b+cc+n2
            if q not in out or out[q]>sp: out[q]=sp
    return out
best={}  # (parity) -> min of sp - 8E
types=0; table=[]
for A in good:
    for B in good:
        sA,dA=A[0],A[1]; sB,dB=B[0],B[1]
        if dA!=dB: continue
        # A = column side (rho), B = row side (rho'). col pairs: sum u = 100 - sB ; row pairs: sum u = 100 - sA
        oA=options(A[2],A[3],A[4],100-sB)
        if not oA: continue
        oB=options(B[2],B[3],B[4],100-sA)
        mn=None
        for q,sp in oA.items():
            if q in oB:
                t=sp+oB[q]
                if mn is None or t<mn: mn=t
        if mn is None: continue
        types+=1
        E=sA+sB; par=dA%2
        val=mn-8*E
        table.append((A[5],B[5],E,mn))
        if par not in best or val<best[par][0]: best[par]=(val,A[5],B[5],E,mn)
print("feasible ordered slice types:",types)
print("min specials-8E even:",best[0]); print("odd:",best.get(1))
# unordered count
und=set(tuple(sorted((x[0],x[1]))) for x in table)
print("unordered slice types:",len(und))
# Final step
for K in range(0,7):
    # 17 SumE <= 1440 + 3600 + 14K? derive: sum sp >= 16 SumE + 20*... use per-slice constants
    ce=-best[0][0]; co=-best[1][0]
    # sum sp >= 16 SumE - ce*(60-K) - co*K ; sum sp <= 1440 - SumE
    ub=Fraction(1440+ce*(60-K)+co*K,17); lb=300+18*K
    print(K,"SumE <=",ub,float(ub),"SumE >=",lb, "CONTRADICTION" if lb>ub else "ok?")
