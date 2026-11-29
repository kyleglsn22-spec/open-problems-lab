import sys, json
from multiprocessing import Pool
from gad import run
from same import gadgets, place
G7=(7,((2,3),(4,5),(6,7),(0,3),(3,6),(4,6),(0,1)),((2,3),(4,5),(6,7),(2,4),(1,4),(5,7),(5,8)))
def half(gA,gB):
    mA,mB=gA[0],gB[0]; nh=mA+mB+2; R=nh-1
    IA,FA=place(gA,0,list(range(1,mA+1)),R); IB,FB=place(gB,0,list(range(mA+1,mA+mB+1)),R)
    TI=IA+IB+[(0,R)]; TF=FA+FB+[(0,R)]
    if len(set(TI))!=nh-1 or len(set(TF))!=nh-1: return None
    miss=len(set(TF)-set(TI)); d=run(nh,miss+4,1,TI,TF)
    if d is None or d-miss<2: return None
    return (nh,TI,TF,d)
def pair(h1,h2,var):
    nh1,I1,F1,d1=h1; nh2,I2,F2,d2=h2; n=nh1+nh2-2; v=nh1-1
    if var&1: I2,F2=F2,I2
    if var&2: mp=lambda a: (n-a)%n if a<nh2-1 else v
    else: mp=lambda a: (v+a)%n if a<nh2-1 else 0
    I=list({tuple(sorted(e)) for e in I1+[tuple(sorted((mp(a),mp(b)))) for a,b in I2]})
    F=list({tuple(sorted(e)) for e in F1+[tuple(sorted((mp(a),mp(b)))) for a,b in F2]})
    if len(I)!=n-1 or len(F)!=n-1: return None
    return n,I,F,d1+d2
H77=half(G7,G7)
MODE=sys.argv[1]
PAIRS=lambda h: [(h,'self')] if MODE=='self' else [(H77,'p77')]
def job(g5):
    out=[]
    for h in (half(G7,g5),half(g5,G7)):
        if h is None: continue
        for h2,tag in PAIRS(h):
            for var in (1,):
                P=pair(h,h2,var)
                if P is None: continue
                n,I,F,dH=P; r=run(n,dH-1,0,I,F)
                if r is not None: return ('HIT',tag,var,n,r,dH,sorted(I),sorted(F))
        out.append('p2')
    return ('none',len(out))
if __name__=='__main__':
    print('H77 d',H77[3],flush=True)
    G5=gadgets(5); print('g5',len(G5),flush=True)
    with Pool(4) as p:
        for k,res in enumerate(p.imap_unordered(job,G5)):
            if res[0]=='HIT': print('COUNTEREXAMPLE',res,flush=True); open('FOUND.txt','a').write(json.dumps(res)+'\n')
            print('done',k,res,flush=True)
