import itertools, sys, time, json
from affine import solve, double, boxfree
def uf_lit(k, gens):
    # gens: list of (fn cell->cell, flip)
    N=k**3; par=list(range(N)); pp=[0]*N
    idx=lambda x,y,z: (x*k+y)*k+z
    def find(a):
        if par[a]==a: return a,0
        r,p=find(par[a]); par[a]=r; pp[a]^=p; return r,pp[a]
    bad=False
    for x,y,z in itertools.product(range(k),repeat=3):
        for g,fl in gens:
            a=idx(x,y,z); b=idx(*g(x,y,z))
            ra,pa=find(a); rb,pb=find(b)
            if ra==rb:
                if pa^pb!=fl: bad=True
            else: par[ra]=rb; pp[ra]=pa^pb^fl
    roots={}
    def lit(x,y,z):
        r,p=find(idx(x,y,z)); v=roots.setdefault(r,len(roots)+1)
        return -v if p else v
    for c in itertools.product(range(k),repeat=3): lit(*c)
    return lit, len(roots), bad
def diag(p): return lambda x,y,z:(p[x],p[y],p[z])
def run(name,k,gens):
    lit,nv,bad=uf_lit(k,gens)
    if bad: print(name,'INCONSISTENT',flush=True); return None
    t=time.time(); f,ncl,dt=solve(k,sym=lit)
    ok = f is not None and boxfree(double(f))
    print(name,'vars',nv,'SAT' if f else 'UNSAT','%.1fs'%(time.time()-t), 'check' if ok else '',flush=True)
    return f
