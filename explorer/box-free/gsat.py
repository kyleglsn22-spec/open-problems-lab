"""Box-free n-cube SAT under a symmetry group (union-find with colour parity). Version 1.
Generators are maps on cells (x,y,z) -> ((x',y',z'), flip) where flip=1 means colour swap."""
import sys, itertools, time, random
from pysat.solvers import Cadical153

def build(n, gens):
    N=n**3; idx=lambda x,y,z:(x*n+y)*n+z
    par=list(range(N)); sg=[0]*N  # sg = parity to parent
    def find(a):
        if par[a]==a: return a,0
        r,p=find(par[a]); par[a]=r; sg[a]^=p; return r, sg[a]
    sys.setrecursionlimit(100000)
    bad=False
    for x in range(n):
        for y in range(n):
            for z in range(n):
                for g in gens:
                    (x2,y2,z2),fl=g(x,y,z)
                    a,b=idx(x,y,z),idx(x2,y2,z2)
                    ra,pa=find(a); rb,pb=find(b)
                    if ra==rb:
                        if pa^pb!=fl: bad=True
                    else:
                        par[ra]=rb; sg[ra]=pa^pb^fl
    if bad: return None
    roots={}; lit=[0]*N
    for a in range(N):
        r,p=find(a)
        if r not in roots: roots[r]=len(roots)+1
        lit[a]=roots[r]*(-1 if p else 1)
    return lit, len(roots)

def solve(n, gens, tl=None, seed=0):
    b=build(n,gens)
    if b is None: return ('INCONSISTENT',0,0,None)
    lit,nv=b; idx=lambda x,y,z:(x*n+y)*n+z
    cls=set()
    P=list(itertools.combinations(range(n),2))
    for (x1,x2) in P:
        for (y1,y2) in P:
            for (z1,z2) in P:
                L=frozenset(lit[idx(x,y,z)] for x in (x1,x2) for y in (y1,y2) for z in (z1,z2))
                if any(-l in L for l in L): continue  # automatically bichromatic
                cls.add(L)
    s=Cadical153()
    for L in cls:
        s.add_clause(sorted(L)); s.add_clause([-l for l in L])
    if not cls: return ('SAT',nv,0,None)
    r=s.solve()
    if not r: return ('UNSAT',nv,len(cls),None)
    m=s.get_model(); val=lambda l: (m[abs(l)-1]>0)^(l<0)
    col=[[[int(val(lit[idx(x,y,z)])) for z in range(n)] for y in range(n)] for x in range(n)]
    return ('SAT',nv,len(cls),col)

def check(col):
    n=len(col); P=list(itertools.combinations(range(n),2))
    for (x1,x2) in P:
        for (y1,y2) in P:
            for (z1,z2) in P:
                s=sum(col[x][y][z] for x in (x1,x2) for y in (y1,y2) for z in (z1,z2))
                if s in (0,8): return False
    return True
