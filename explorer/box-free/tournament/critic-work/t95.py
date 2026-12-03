# independent re-derivation of the T95 slice-type table (exact integers / Fractions)
from fractions import Fraction as Fr
import itertools
def sides():
    out=[]
    # multisets over values -3..3 given by counts; entries with |v|>=2: at most a few; enumerate counts
    for c3 in range(2):
      for cm3 in range(2):
        for c2 in range(3):
          for cm2 in range(3):
            for p in range(0,21):
              for m in range(0,21):
                k=c3+cm3+c2+cm2+p+m
                if k>20: continue
                vals=[(3,c3),(-3,cm3),(2,c2),(-2,cm2),(1,p),(-1,m),(0,20-k)]
                vals=[(v,c) for v,c in vals if c]
                ok=True; n1=n2=n0=0
                for a,(v,c) in enumerate(vals):
                    d=abs(2*v); w=c*(c-1)//2
                    if w:
                        if d>2: ok=False
                        elif d==2:n2+=w
                        elif d==1:n1+=w
                        else:n0+=w
                    for (v2,cc) in vals[a+1:]:
                        d=abs(v+v2); w=c*cc
                        if d>2: ok=False
                        elif d==2:n2+=w
                        elif d==1:n1+=w
                        else:n0+=w
                if not ok: continue
                s=sum(v*v*c for v,c in vals); delta=sum(v*c for v,c in vals)
                out.append(dict(name=tuple(vals),s=s,delta=delta,n0=n0,n1=n1,n2=n2))
    return out
S=sides()
print('all sides with pair sums in [-2,2]:',len(S), ' with |delta|<=1:',sum(abs(a['delta'])<=1 for a in S))
def opts(a,sother):
    # feasible (T2 = sum t^2, specials) for this side given other side energy
    res={}
    tot=100-sother
    base=a['n1']+2*a['n2']
    for b in range(0,a['n0']+1):
        if base+4*b>tot: break
        for c in range(0,a['n1']+1):
            rem=tot-base-4*b-2*c
            if rem<0: break
            if rem%2: continue
            u=rem//2
            if u+b>a['n0']: continue
            T2=2*tot-(a['n1']-c)+3*c+8*b   # sum t^2
            sp=a['n2']+c+2*b
            if T2 not in res or sp<res[T2]: res[T2]=sp
    return res
ev=[];od=[]; nfeas=0
S1=[a for a in S if abs(a['delta'])<=1]
for a in S1:
    for b in S1:
        if a['delta']!=b['delta']: continue
        oa=opts(a,b['s']); ob=opts(b,a['s'])
        best=None
        for T2,spa in oa.items():
            if T2 in ob:
                v=spa+ob[T2]
                if best is None or v<best: best=v
        if best is None: continue
        nfeas+=1
        (ev if a['delta']==0 else od).append((a['s']+b['s'],best,a['name'],b['name']))
print('feasible slice types',nfeas)
for nm,L,off in (('even',ev,60),('odd',od,60)):
    w=min(t[1]-8*t[0]+off for t in L)
    print(nm,'min sp-8en+60 =',w,'attained',[t for t in L if t[1]-8*t[0]+off==w])
    best={}
    for t in L:
        if t[0] not in best or t[1]<best[t[0]][1]: best[t[0]]=t
    for k in sorted(best): print('   en',k,'min sp',best[k][1],best[k][2],'|',best[k][3])
# final arithmetic exact: 17*SumE <= 5040+14K and SumE >= 300+18K
for K in range(7):
    ub=Fr(5040+14*K,17); lb=300+18*K
    print('K',K,'upper',ub,float(ub),'lower',lb,'contradiction',lb>ub)
# true LP optimum check: minimise demand - supply with exact per-type sp, K=0: choose mixture of even types with mean energy >=10 (SumE>=300 -> sum en = 2SumE>=600)
import itertools
pe=sorted(set((t[0],t[1]) for t in ev))
bestv=None
for A in pe:
    for B in pe:
        if A[0]<=B[0] and B[0]>=10 :
            # mixture hitting mean energy exactly E for E in [10, ...]: demand(E) - supply(E), supply per slice = (1440 - 30E)/60 = 24 - E/2
            if A[0]==B[0]: cand=[(Fr(B[0]),Fr(B[1]))]
            else:
                f=max(Fr(0),Fr(10-A[0],B[0]-A[0])); cand=[(A[0]+f*(B[0]-A[0]), A[1]+f*(B[1]-A[1]))]
            for E,sp in cand:
                gap=sp-(24-E/2)
                if bestv is None or gap<bestv[0]: bestv=(gap,E,sp,A,B)
print('min over 2-type even mixtures (mean en>=10) of demand-supply per slice:',bestv)
