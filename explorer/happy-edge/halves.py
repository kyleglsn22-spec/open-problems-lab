import sys, itertools
from gad import *
sizes=[int(x) for x in sys.argv[1].split(',')]
def gadgets(m):
    TIs=nc_trees(m+1); TFs=[tuple((a+1,b+1) for a,b in t) for t in nc_trees(m+1)]
    out=[]
    def place1(S): return [tuple(sorted(e)) for e in S]
    for SI in TIs:
        for SF in TFs:
            TI=list(SI)+[(0,m+1)]; TF=list(SF)+[(0,m+1)]
            miss=len(set(TF)-set(TI))
            if miss==0: continue
            d=run(m+2,miss+3,1,TI,TF)
            if d is not None and d>miss:
                out.append((m,SI,SF))
                # mirrored orientation: T_I attaches right, T_F left
                mir=lambda S: tuple(tuple(sorted((m+1-a,m+1-b))) for a,b in S)
                out.append((m,mir(SI),mir(SF)))
    return out
G=[]
for m in sizes: G+=gadgets(m)
print("gadgets",len(G),flush=True)
def place(g,x,zs,y):
    m,SI,SF=g; mp={0:x,m+1:y}; mp.update({i+1:z for i,z in enumerate(zs)})
    f=lambda S:[tuple(sorted((mp[a],mp[b]))) for a,b in S]
    return f(SI),f(SF)
# halves: arc L(=left end), groups, R
halves=[]
import json
NH=int(sys.argv[2]); hout=open(f'halves_{NH}.jsonl','w')
for gA in G:
    for gB in G:
        mA,mB=gA[0],gB[0]; nh=mA+mB+2; L=0; R=nh-1
        if nh!=NH: continue
        A=list(range(1,mA+1)); B=list(range(mA+1,mA+mB+1))
        IA,FA=place(gA,L,A,R); IB,FB=place(gB,L,B,R)
        TI=IA+IB+[(L,R)]; TF=FA+FB+[(L,R)]
        if len(set(TI))!=nh-1 or len(set(TF))!=nh-1: continue
        miss=len(set(TF)-set(TI))
        d=run(nh,miss+4,1,TI,TF)
        if d is not None and d-miss>=2:
            halves.append((nh,TI,TF,d,miss)); hout.write(json.dumps({'nh':nh,'TI':sorted(TI),'TF':sorted(TF),'d':d,'miss':miss})+'\n'); hout.flush()
print("halves with 2 parkings:",len(halves),flush=True); sys.exit()
tested=0
for h1 in halves:
    for h2 in halves:
        nh1,I1,F1,d1,_=h1; nh2,I2,F2,d2,_=h2
        n=nh1+nh2-2; u=0; v=nh1-1
        # half2 arc goes v -> ... -> u : local 0 -> v, local i -> v+i, local nh2-1 -> u (=0 mod n)
        mp=lambda a: (v+a)%n if a<nh2-1 else 0
        I=I1+[tuple(sorted((mp(a),mp(b)))) for a,b in I2]; F=F1+[tuple(sorted((mp(a),mp(b)))) for a,b in F2]
        I=list(set(I)); F=list(set(F))
        if len(I)!=n-1 or len(F)!=n-1: continue
        dH=d1+d2; tested+=1
        r=run(n,dH-1,0,I,F)
        if r is not None:
            print("COUNTEREXAMPLE n=",n,"d<=",r,"dH=",dH,"TI",sorted(I),"TF",sorted(F),flush=True); sys.exit()
print("tested",tested,"no counterexample")
