"""Prime-order symmetry sweep for box-free n-cubes. Version 1.
A symmetry is g = (axis perm, per-axis perms, colour flip) with g^p = id, p prime.
Conjugacy-class representatives:
  A(p; k1,k2,k3; e): each axis maps to itself; axis i gets k_i disjoint p-cycles; e = colour flip (p = 2 only).
  B: (x,y,z) -> (y,z,x)  (p = 3).
  C(k; e): (x,y,z) -> (y,x,g(z)), g = k transpositions on z; e = colour flip (p = 2).
"""
import sys, itertools, json, time, multiprocessing as mp
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import gsat

def cyc(p,k):
    def f(v):
        if v < p*k: j,i=divmod(v,p); return j*p+(i+1)%p
        return v
    return f

def classes(n):
    out=[]
    for p in [2,3,5,7,11,13,17]:
        K=n//p
        for ks in itertools.combinations_with_replacement(range(K,-1,-1),3):
            ks=tuple(sorted(ks,reverse=True))
            for e in ([0,1] if p==2 else [0]):
                if ks==(0,0,0) and e==0: continue
                out.append(('A',p,ks,e))
    out.append(('B',3,(),0))
    for k in range(n//2+1):
        for e in (0,1): out.append(('C',2,(k,),e))
    return sorted(set(out))

def gen(n,c):
    t,p,ks,e=c
    if t=='A':
        f=[cyc(p,k) for k in ks]
        return lambda x,y,z: ((f[0](x),f[1](y),f[2](z)),e)
    if t=='B':
        return lambda x,y,z: ((y,z,x),0)
    g=cyc(2,ks[0])
    return lambda x,y,z: ((y,x,g(z)),e)

def norbits(n,c):
    b=gsat.build(n,[gen(n,c)])
    return None if b is None else b[1]

def work(args):
    n,c=args
    t0=time.time()
    r,nv,ncl,col=gsat.solve(n,[gen(n,c)])
    rec={'n':n,'class':c,'result':r,'vars':nv,'secs':round(time.time()-t0,1)}
    if col is not None:
        rec['verified']=gsat.check(col); rec['colouring']=col
    return rec

if __name__=='__main__':
    n=int(sys.argv[1]); tl=int(sys.argv[2]); jobs=int(sys.argv[3]); log=sys.argv[4]
    done=set()
    try:
        for l in open(log): d=json.loads(l); done.add(json.dumps(d['class']))
    except FileNotFoundError: pass
    cl=[(norbits(n,c),c) for c in classes(n)]
    cl=sorted([(v,c) for v,c in cl if v is not None])
    inc=[c for c in classes(n) if norbits(n,c) is None]
    with open(log,'a') as fh:
        for c in inc:
            if json.dumps(list(c)) not in done:
                fh.write(json.dumps({'n':n,'class':c,'result':'INCONSISTENT'})+'\n')
    print(n,'classes',len(cl)+len(inc),'inconsistent',len(inc),flush=True)
    for v,c in cl:
        if json.dumps(list(c)) in done: continue
        with mp.Pool(1) as pool:
            a=pool.apply_async(work,((n,c),))
            try: rec=a.get(tl)
            except mp.TimeoutError: rec={'n':n,'class':c,'result':'TIMEOUT','vars':v,'secs':tl}
            pool.terminate()
        with open(log,'a') as fh: fh.write(json.dumps(rec)+'\n')
        print(rec['result'],c,v,rec.get('secs'),flush=True)
        if rec['result']=='SAT': print('HIT',c,rec.get('verified'),flush=True)
