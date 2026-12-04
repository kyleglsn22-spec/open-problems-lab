# Large-neighbourhood test around stack80: keep all cells outside the freed rows/columns, re-solve the freed ones,
# ask for N >= T constant cells.  UNSAT = no better stack agrees with stack80 outside the freed lines.
# usage: lns.py T rows(comma list or -) cols(comma list or -) [solver]
import sys, itertools, time
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
T=int(sys.argv[1]); FR=[] if sys.argv[2]=='-' else list(map(int,sys.argv[2].split(',')))
FC=[] if sys.argv[3]=='-' else list(map(int,sys.argv[3].split(','))); solver=sys.argv[4] if len(sys.argv)>4 else 'cadical153'
L=[l.strip() for l in open(sys.argv[5] if len(sys.argv)>5 else '../tournament/seat-scripts/a/stack80.txt') if l.strip()]; k=20
A=[[list(map(int,L[z*k+r])) for r in range(k)] for z in range(3)]
TYPES=[(1,1,1),(1,1,0),(1,0,1),(0,1,1),(0,0,0),(0,0,1),(0,1,0),(1,0,0)]
SL=[(0,1),(0,2),(0,3),(4,5),(4,6),(4,7)]
nv=0
def new():
    global nv; nv+=1; return nv
cl=[]
free=lambda r,c: r in FR or c in FC
X={}; 
def inslot(i,r,c):   # returns True/False for fixed cells, or list of literals (OR) for free cells
    if free(r,c): return [X[r,c][SL[i][0]],X[r,c][SL[i][1]]]
    t=TYPES.index((A[0][r][c],A[1][r][c],A[2][r][c])); return t in SL[i]
for r in range(k):
    for c in range(k):
        if free(r,c):
            X[r,c]=[new() for _ in range(8)]; cl.append(X[r,c][:])
            for a,b in itertools.combinations(X[r,c],2): cl.append([-a,-b])
G={}
for i in range(6):
    for r in range(k):
        for c in range(k):
            v=inslot(i,r,c)
            if isinstance(v,list):
                g=new(); cl.append([-g]+v); cl.append([g,-v[0]]); cl.append([g,-v[1]]); G[i,r,c]=g
            else: G[i,r,c]=v
    for r1,r2 in itertools.combinations(range(k),2):
        for c1,c2 in itertools.combinations(range(k),2):
            cells=[G[i,r1,c1],G[i,r1,c2],G[i,r2,c1],G[i,r2,c2]]
            if any(x is False for x in cells): continue
            lits=[-x for x in cells if x is not True]
            assert lits, 'fixed part has a box'
            cl.append(lits)
fixedN=sum(1 for r in range(k) for c in range(k) if not free(r,c) and A[0][r][c]==A[1][r][c]==A[2][r][c])
lits=[X[rc][0] for rc in X]+[X[rc][4] for rc in X]
e=CardEnc.atleast(lits=lits,bound=T-fixedN,top_id=nv,encoding=EncType.seqcounter); cl.extend(e.clauses)
print('T',T,'free rows',FR,'cols',FC,'fixedN',fixedN,'vars',max(nv,e.nv),'clauses',len(cl),flush=True)
t0=time.time()
with Solver(name=solver,bootstrap_with=cl) as s:
    res=s.solve(); print('RESULT','SAT' if res else 'UNSAT','%.1fs'%(time.time()-t0),flush=True)
    if res:
        m=set(x for x in s.get_model() if x>0)
        for (r,c),xs in X.items():
            t=[tt for tt in range(8) if xs[tt] in m][0]
            for z in range(3): A[z][r][c]=TYPES[t][z]
        for z in range(3):
            for r in range(k): print(''.join(map(str,A[z][r])))
            print()
