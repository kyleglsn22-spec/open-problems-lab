"""Sweep ansätze with a proper subgroup of diagonal shifts (shift s > 1 dividing q), optional rotation,
multipliers and fixed points, for larger n.  Writes SAT colourings to sol_<n>.jsonl (box-checked)."""
import sys, os, json, math, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ansatz import run_spec, S
from multiprocessing import Pool
def specs(n):
    out=[]
    for f in (0,1,2):
        q=n-f
        for s in [d for d in range(1,q) if q % d == 0]:
            if q//s < 3: continue
            units=[u for u in range(2,q) if math.gcd(u,q)==1]
            for H in ['1']+[str(u) for u in units]:
                for rot in (1,0):
                    for tflip in ((0,1) if (q//s)%2==0 else (0,)):
                        out.append(S(n=n,q=q,shift=s,tflip=tflip,H=H,rot=rot))
    # most symmetric first: small orbit count ~ fewer vars; approximate by (shift small, rot, H)
    out.sort(key=lambda sp: (int(dict(kv.split('=') for kv in sp.split(','))['shift']), -int(dict(kv.split('=') for kv in sp.split(','))['rot'])))
    return out
def job(sp):
    r=run_spec(sp, CAP)
    if r['result']=='SAT':
        n=int(sp.split(',')[0][2:])
        with open(f'sol_{n}.jsonl','a') as f: f.write(json.dumps(r)+'\n')
    return {k:v for k,v in r.items() if k!='colouring'}
CAP=float(os.environ.get('CAP','300'))
if __name__=='__main__':
    ns=[int(x) for x in sys.argv[1].split(',')]
    allspecs=[sp for n in ns for sp in specs(n)]
    seen=set()
    log=sys.argv[2]
    if os.path.exists(log): seen={json.loads(l)['spec'] for l in open(log) if l.strip()}
    todo=[s for s in allspecs if s not in seen]
    for s in todo: print(s)
