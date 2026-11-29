import sys, time, json, itertools
from gsat import solve, check
from multiprocessing import Pool
n=int(sys.argv[1])
def job(a):
    tflip, rot, U, negmode = a
    g=[lambda x,y,z:(((x+1)%n,(y+1)%n,(z+1)%n),tflip)]
    for u in U: g.append(lambda x,y,z,u=u:(((u*x)%n,(u*y)%n,(u*z)%n),0))
    if rot: g.append(lambda x,y,z:((y,z,x),0))
    if negmode is not None: g.append(lambda x,y,z:(((-1-x)%n,(-1-y)%n,(-1-z)%n),negmode))
    t=time.time(); r=solve(n,g)
    ok=check(r[3]) if r[0]=='SAT' else None
    if ok:
        with open(f'sol_{n}.jsonl','a') as fh: fh.write(json.dumps({'n':n,'twist':a,'col':r[3]})+'\n')
    return (n,a,r[0],r[1],r[2],round(time.time()-t,1),ok)
import math
units=[u for u in range(2,n) if math.gcd(u,n)==1]
Us=[[]]+[[u] for u in units]
jobs=[(tf,rot,U,neg) for tf in (1,0) for rot in (True,False) for U in Us for neg in (None,0,1)]
jobs.sort(key=lambda j:(-(len(j[2])+(2 if j[1] else 0)+(1 if j[3] is not None else 0))))
with Pool(2) as p:
    for r in p.imap_unordered(job,jobs):
        print(r,flush=True)
        if r[-1]: print('SOLUTION FOUND',flush=True)
