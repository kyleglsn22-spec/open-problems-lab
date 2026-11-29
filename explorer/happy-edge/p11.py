import sys, json, random
from multiprocessing import Pool
from pt import inst, H
from gad import run
def test(args):
    i,j,var=args
    n,I,F=inst(H[i],H[j],var)
    if len(I)!=n-1 or len(F)!=n-1: return None
    dH=H[i]['d']+H[j]['d']
    r=run(n,dH-1,0,I,F)
    return (i,j,var,r,dH,sorted(I),sorted(F)) if r is not None else None
tasks=[(i,i,v) for i in range(len(H)) for v in range(4)]
random.seed(1); cross=[(i,j,v) for i in range(len(H)) for j in range(len(H)) if i!=j for v in range(4)]
random.shuffle(cross); tasks+=cross
with Pool(4) as p:
    for k,res in enumerate(p.imap_unordered(test,tasks,chunksize=4)):
        if k%500==0: print('done',k,flush=True)
        if res: print('COUNTEREXAMPLE',res,flush=True); open('FOUND.txt','a').write(json.dumps(res)+'\n')
