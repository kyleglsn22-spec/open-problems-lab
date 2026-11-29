import sys, json, time
from gad import *
H=[json.loads(l) for l in open('halves_11.jsonl')]
def inst(h1,h2,var):
    nh1,nh2=h1['nh'],h2['nh']; n=nh1+nh2-2; v=nh1-1
    I2=[tuple(e) for e in h2['TI']]; F2=[tuple(e) for e in h2['TF']]
    if var&1: I2,F2=F2,I2
    if var&2: mp=lambda a: (n-a)%n if a<nh2-1 else v
    else: mp=lambda a: (v+a)%n if a<nh2-1 else 0
    I=list({tuple(sorted(e)) for e in [tuple(x) for x in h1['TI']]+[tuple(sorted((mp(a),mp(b)))) for a,b in I2]})
    F=list({tuple(sorted(e)) for e in [tuple(x) for x in h1['TF']]+[tuple(sorted((mp(a),mp(b)))) for a,b in F2]})
    return n,I,F
if __name__=='__main__':
    for var in range(4):
        t=time.time(); n,I,F=inst(H[0],H[0],var)
        if len(I)!=n-1 or len(F)!=n-1: print(var,'bad'); continue
        dH=H[0]['d']*2
        print(var, run(n,dH-1,0,I,F), 'dH',dH, round(time.time()-t,1),flush=True)
