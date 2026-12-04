# Perfect-triple test with a permutation ("which line is this row") encoding.
# Each of the six slots is PG(2,q) minus a flag under its own row->line and column->point bijections.
# usage: perm.py q [solver] [extra]
import sys, itertools, time
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
q=int(sys.argv[1]); solver=sys.argv[2] if len(sys.argv)>2 else 'cadical153'
if q==4:
    add=lambda a,b:a^b
    MUL=[[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]]; mul=lambda a,b:MUL[a][b]
else:
    add=lambda a,b:(a+b)%q; mul=lambda a,b:(a*b)%q
def norm(v):
    for x in v:
        if x:
            inv=[y for y in range(1,q) if mul(x,y)==1][0]; return tuple(mul(inv,y) for y in v)
pts=sorted({norm(v) for v in itertools.product(range(q),repeat=3) if any(v)})
dot=lambda a,b:add(add(mul(a[0],b[0]),mul(a[1],b[1])),mul(a[2],b[2]))
P0=pts[0]; L0=[l for l in pts if dot(l,P0)==0][0]
PT=[p for p in pts if p!=P0]; LN=[l for l in pts if l!=L0]; k=len(PT)
inc=[[int(dot(l,p)==0) for p in PT] for l in LN]
assert sum(map(sum,inc))==k*(q+1)-q
nv=0
def new():
    global nv; nv+=1; return nv
cl=[]
R=[[[new() for l in range(k)] for r in range(k)] for i in range(6)]
C=[[[new() for p in range(k)] for c in range(k)] for i in range(6)]
H=[[[new() for l in range(k)] for c in range(k)] for i in range(6)]
G=[[[new() for c in range(k)] for r in range(k)] for i in range(6)]
def exactly1(vs):
    cl.append(list(vs))
    for a,b in itertools.combinations(vs,2): cl.append([-a,-b])
for i in range(6):
    for r in range(k): exactly1(R[i][r]); exactly1([R[i][x][r] for x in range(k)])
    for c in range(k): exactly1(C[i][c]); exactly1([C[i][x][c] for x in range(k)])
    for c in range(k):
        for l in range(k):
            on=[C[i][c][p] for p in range(k) if inc[l][p]]
            cl.append([-H[i][c][l]]+on)
            for v in on: cl.append([-v,H[i][c][l]])
    for r in range(k):
        for c in range(k):
            for l in range(k):
                cl.append([-R[i][r][l],-H[i][c][l],G[i][r][c]]); cl.append([-R[i][r][l],H[i][c][l],-G[i][r][c]])
for r in range(k):
    for c in range(k):
        e=[G[i][r][c] for i in range(3)]; f=[G[i][r][c] for i in range(3,6)]
        cl.append(e+f)
        for a in e:
            for b in f: cl.append([-a,-b])
        for t in (e,f):
            for x,y,z in ((0,1,2),(0,2,1),(1,2,0)): cl.append([-t[x],-t[y],t[z]])
for r in range(k): cl.append([R[0][r][r]]); cl.append([C[0][r][r]])
opts=sys.argv[3] if len(sys.argv)>3 else ''
if 'p' in opts:   # parity: each row / column is deficient in an even number of slots
    dl=[l for l in range(k) if dot(LN[l],P0)==0]; dp=[p for p in range(k) if dot(L0,PT[p])==0]
    assert len(dl)==q and len(dp)==q
    for x in range(k):
        for fam,dset in ((R,dl),(C,dp)):
            dv=[]
            for i in range(6):
                v=new(); on=[fam[i][x][y] for y in dset]; cl.append([-v]+on)
                for o in on: cl.append([-o,v])
                dv.append(v)
            for signs in itertools.product((1,-1),repeat=6):
                if sum(1 for z in signs if z<0)%2==1: cl.append([sg*v for sg,v in zip(signs,dv)])
if 'c' in opts:   # explicit C4-freeness on the cell variables
    for i in range(6):
        for r1,r2 in itertools.combinations(range(k),2):
            for c1,c2 in itertools.combinations(range(k),2):
                cl.append([-G[i][r1][c1],-G[i][r1][c2],-G[i][r2][c1],-G[i][r2][c2]])
print('q',q,'k',k,'vars',nv,'clauses',len(cl),flush=True)
t=time.time()
with Solver(name=solver,bootstrap_with=cl) as s:
    res=s.solve()
    print('RESULT','SAT' if res else 'UNSAT','%.1fs'%(time.time()-t),flush=True)
    if res:
        m=set(x for x in s.get_model() if x>0)
        for i in range(6):
            for r in range(k): print(''.join('1' if G[i][r][c] in m else '0' for c in range(k)))
            print()
