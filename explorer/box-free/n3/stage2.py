# Stage 2: colour-1 side fixed (three C4-free pieces with a common kernel); fill the uncovered cells with colour-0 types
# (000,001,010,100) so that the three colour-0 slots are C4-free and at least T0 cells are 000.  usage: stage2.py file T0
import sys, itertools, time
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
L=[l.strip() for l in open(sys.argv[1]) if l.strip()]; T0=int(sys.argv[2]); k=20
G=[[list(map(int,L[q*k+r])) for r in range(k)] for q in range(3)]
cov=[[sum(G[q][r][c] for q in range(3)) for c in range(k)] for r in range(k)]
t1=sum(x==3 for r in cov for x in r); U0=[(r,c) for r in range(k) for c in range(k) if cov[r][c]==0]
nv=0
def new():
    global nv; nv+=1; return nv
cl=[]; X={rc:[new() for _ in range(4)] for rc in U0}   # 0:000 1:001 2:010 3:100 ; slot j uses types {0, j+1}
for rc,xs in X.items():
    cl.append(xs[:])
    for a,b in itertools.combinations(xs,2): cl.append([-a,-b])
for j in range(3):
    g={}
    for rc,xs in X.items():
        v=new(); cl.append([-v,xs[0],xs[j+1]]); cl.append([v,-xs[0]]); cl.append([v,-xs[j+1]]); g[rc]=v
    for r1,r2 in itertools.combinations(range(k),2):
        for c1,c2 in itertools.combinations(range(k),2):
            q=[(r1,c1),(r1,c2),(r2,c1),(r2,c2)]
            if all(x in g for x in q): cl.append([-g[x] for x in q])
e=CardEnc.atleast(lits=[xs[0] for xs in X.values()],bound=T0,top_id=nv,encoding=EncType.seqcounter); cl.extend(e.clauses)
print('t1',t1,'uncovered',len(U0),'T0',T0,'=> N would be',t1+T0,flush=True)
t=time.time()
with Solver(name='cadical153',bootstrap_with=cl) as s:
    res=s.solve(); print('RESULT','SAT' if res else 'UNSAT','%.1fs'%(time.time()-t),flush=True)
