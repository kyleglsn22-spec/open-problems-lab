import sys, json
from multiprocessing import Pool
from gad import *
exec(open('search3.py').read().split('G=[]')[0].split('sizes=')[0])
def gadgets(m):
    TIs=nc_trees(m+1); TFs=[tuple((a+1,b+1) for a,b in t) for t in nc_trees(m+1)]
    jobs=[(m,SI,SF) for SI in TIs for SF in TFs]
    with Pool(4) as p: res=p.map(gtest,jobs,chunksize=50)
    return [r for r in res if r]
def gtest(g):
    m,SI,SF=g; TI=list(SI)+[(0,m+1)]; TF=list(SF)+[(0,m+1)]
    miss=len(set(TF)-set(TI))
    if miss==0: return None
    d=run(m+2,miss+3,1,TI,TF)
    return g if d is not None and d>miss else None
def place(g,x,zs,y):
    m,SI,SF=g; mp={0:x,m+1:y}; mp.update({i+1:z for i,z in enumerate(zs)})
    f=lambda S:[tuple(sorted((mp[a],mp[b]))) for a,b in S]
    return f(SI),f(SF)
def full(g):
    m=g[0]; nh=2*m+2; R=nh-1
    IA,FA=place(g,0,list(range(1,m+1)),R); IB,FB=place(g,0,list(range(m+1,2*m+1)),R)
    TI=IA+IB+[(0,R)]; TF=FA+FB+[(0,R)]
    if len(set(TI))!=nh-1 or len(set(TF))!=nh-1: return None
    miss=len(set(TF)-set(TI)); d=run(nh,miss+4,1,TI,TF)
    if d is None or d-miss<2: return None
    n=2*nh-2; out=[]
    for var in range(4):
        I2,F2=TI,TF
        if var&1: I2,F2=F2,I2
        if var&2: mp=lambda a: (n-a)%n if a<nh-1 else R
        else: mp=lambda a: (R+a)%n if a<nh-1 else 0
        I=list({tuple(sorted(e)) for e in TI+[tuple(sorted((mp(a),mp(b)))) for a,b in I2]})
        F=list({tuple(sorted(e)) for e in TF+[tuple(sorted((mp(a),mp(b)))) for a,b in F2]})
        if len(I)!=n-1 or len(F)!=n-1: continue
        r=run(n,2*d-1,0,I,F)
        out.append((var,r))
        if r is not None: return ('HIT',g,var,r,2*d,sorted(I),sorted(F))
    return ('half',g,d,miss,out)
if __name__=='__main__':
    m=int(sys.argv[1]); G=gadgets(m); print('gadgets',len(G),flush=True)
    with Pool(4) as p:
        nh=0
        for res in p.imap_unordered(full,G):
            if res is None: continue
            if res[0]=='HIT': print('COUNTEREXAMPLE',res,flush=True); open('FOUND.txt','a').write(str(res)+'\n')
            else: nh+=1
        print('p2 halves',nh,flush=True)
