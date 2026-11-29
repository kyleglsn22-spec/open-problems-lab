import sys, time, itertools
from gsat import solve, check
from multiprocessing import Pool
def gens_for(n, U, rot, neg):
    g=[lambda x,y,z:(((x+1)%n,(y+1)%n,(z+1)%n),0)]
    for u in U: g.append(lambda x,y,z,u=u:(((u*x)%n,(u*y)%n,(u*z)%n),0))
    if rot: g.append(lambda x,y,z:((y,z,x),0))
    if neg is not None: g.append(lambda x,y,z:(((-x)%n,(-y)%n,(-z)%n),neg))
    return g
def units(n): return [u for u in range(2,n) if __import__('math').gcd(u,n)==1]
def subgroups(n):
    us=[1]+units(n); out=set()
    for u in us:
        H={1}; x=u
        while x not in H: H.add(x); x=(x*u)%n
        out.add(frozenset(H))
    return sorted(out,key=len)
def job(args):
    n,H,rot,neg=args
    t=time.time(); r=solve(n,gens_for(n,[u for u in H if u!=1],rot,neg))
    ok = check(r[3]) if r[0]=='SAT' else None
    return (n,sorted(H),rot,neg,r[0],r[1],r[2],round(time.time()-t,1),ok, r[3] if r[0]=='SAT' else None)
if __name__=='__main__':
    ns=[int(a) for a in sys.argv[1].split(',')]
    jobs=[(n,H,rot,neg) for n in ns for H in subgroups(n) for rot in (True,False) for neg in (None,0,1)]
    jobs.sort(key=lambda j:(-len(j[1]) - (3 if j[2] else 0)))  # most symmetric first
    with Pool(3) as p:
        for res in p.imap_unordered(job, jobs):
            print(res[:9], flush=True)
            if res[4]=='SAT' and res[8]:
                import json
                with open(f'sol_{res[0]}.jsonl','a') as f: f.write(json.dumps({'n':res[0],'H':res[1],'rot':res[2],'neg':res[3],'col':res[9]})+'\n')
                print('SOLUTION FOUND n =', res[0], flush=True)
