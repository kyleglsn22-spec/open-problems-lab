"""Cube-and-conquer v2 for affine-box-free k-cubes (doubling route: a hit gives a box-free 2k-cube).
WLOG f(x,0,0)=f(0,y,0)=f(0,0,z)=0 (adding a function of one coordinate preserves affine-box-freeness).
Permuting z in 1..k-1 keeps that normalisation, so WLOG f(1,1,z)=[1<=z<=p]. Inside the two z-blocks
{1..p} and {p+1..k-1} we may still permute, so WLOG f(2,2,z) is 1 on the first a of block 1 and on the
first b of block 2. Cube = (p,a,b), 0<=a<=p, 0<=b<=k-1-p. Cubes are listed in a fixed order, index 0..N-1.
Helper chunks: chunk j = cubes 2j and 2j+1 of k = 9 (83 chunks), 2400 s cap per cube (80 min per chunk).
  python3 affcc2.py chunk --id J --log ../logs/k9-chunk-J.jsonl      (resumable: skips cubes already in the log)
  python3 affcc2.py range k i0 i1 [--cap SECONDS] [--log file]
  python3 affcc2.py selftest                                           (k = 7 cube 1 is SAT in ~10 s)
Result per cube: SAT (an affine-box-free k-cube; its doubling is re-checked box by box and saved in the log),
UNSAT (no such f in this cube), TIMEOUT (cap reached; a real result too, report it)."""
import sys, os, itertools, time, json, argparse
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pysat.solvers import Cadical153
from affine import PAT, double, boxfree
def cubes(k):
    return [(p,a,b) for p in range(k) for a in range(p+1) for b in range(k-p)]
def var(k,x,y,z): return x*k*k+y*k+z+1
def assumptions(k,p,a,b):
    A=[]
    for z in range(1,k):
        A.append(var(k,1,1,z) if z<=p else -var(k,1,1,z))
        on = (z<=a) if z<=p else (z-p<=b)
        A.append(var(k,2,2,z) if on else -var(k,2,2,z))
    return A
def base(k):
    s=Cadical153(); P=list(itertools.combinations(range(k),2))
    for (x1,x2) in P:
        for (y1,y2) in P:
            for (z1,z2) in P:
                L=[var(k,x,y,z) for x in (x1,x2) for y in (y1,y2) for z in (z1,z2)]
                for pat in PAT: s.add_clause([(-l if p else l) for l,p in zip(L,pat)])
    for t in range(k):
        s.add_clause([-var(k,t,0,0)]); s.add_clause([-var(k,0,t,0)]); s.add_clause([-var(k,0,0,t)])
    return s
def work(k,cube,q):
    s=base(k); r=s.solve(assumptions=assumptions(k,*cube)); f=None
    if r:
        m=set(u for u in s.get_model() if u>0)
        f=[[[int(var(k,x,y,z) in m) for z in range(k)] for y in range(k)] for x in range(k)]
    q.put((r,f))
import multiprocessing as mp
VERSION='box-free/doubling/affcc2.py v1'
def run_cube(k,i,cap):
    C=cubes(k); q=mp.Queue(); pr=mp.Process(target=work,args=(k,C[i],q)); t=time.time(); pr.start()
    r,f=None,None
    try: r,f=q.get(timeout=cap)
    except Exception: pass
    if pr.is_alive(): pr.terminate()
    pr.join()
    rec={'k':k,'cube':i,'pab':list(C[i]),'result':{True:'SAT',False:'UNSAT',None:'TIMEOUT'}[r],
         'secs':round(time.time()-t,1),'version':VERSION}
    if r:
        c=double(f); assert boxfree(c), 'doubling has a monochromatic box'
        rec['f']=["".join(str(v) for row in pl for v in row) for pl in f]
        rec['cube2k']=["".join(str(v) for row in pl for v in row) for pl in c]
    return rec
def run(k,idx,cap,log):
    done=set()
    if log and os.path.exists(log): done={json.loads(l)['cube'] for l in open(log) if l.strip()}
    for i in idx:
        if i in done: continue
        rec=run_cube(k,i,cap)
        if log:
            with open(log,'a') as fh: fh.write(json.dumps(rec)+'\n')
        print(json.dumps({x:y for x,y in rec.items() if x not in ('f','cube2k')}),flush=True)
        if rec['result']=='SAT':
            print("HIT: affine-box-free %d-cube found; doubling gives a box-free %d-cube. Stop and post the log in the issue."%(k,2*k)); break
if __name__=="__main__":
  ap=argparse.ArgumentParser(); ap.add_argument('mode',choices=['chunk','range','selftest']); ap.add_argument('args',nargs='*',type=int)
  ap.add_argument('--id',type=int); ap.add_argument('--cap',type=float,default=2400); ap.add_argument('--log'); a=ap.parse_args()
  if a.mode=='selftest':
      rec=run_cube(7,1,120); assert rec['result']=='SAT', rec; print('selftest ok: k=7 cube 1 SAT in %.1f s'%rec['secs'])
  elif a.mode=='chunk':
      n=len(cubes(9)); assert 0<=a.id<(n+1)//2, 'chunk id out of range'
      run(9,[i for i in (2*a.id,2*a.id+1) if i<n],a.cap,a.log)
  else:
      k,i0,i1=a.args; run(k,range(i0,min(i1,len(cubes(k)))),a.cap,a.log)
