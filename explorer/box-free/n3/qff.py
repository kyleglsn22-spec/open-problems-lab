# Q(f,f'): is there a box-free 20x20x3 stack in which rows 0..f-1 and columns 0..f'-1 each have >=5 constant cells,
# with every slot degree <=5 on every line?  (N >= 85 would need f,f' >= 5.)   usage: qff.py f f' [solver] [k]
import sys, itertools, time
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
f=int(sys.argv[1]); fp=int(sys.argv[2]); solver=sys.argv[3] if len(sys.argv)>3 else 'cadical153'
k=int(sys.argv[4]) if len(sys.argv)>4 else 20; dmax=int(sys.argv[5]) if len(sys.argv)>5 else 5
TYPES=[(1,1,1),(1,1,0),(1,0,1),(0,1,1),(0,0,0),(0,0,1),(0,1,0),(1,0,0)]
SL=[(0,1),(0,2),(0,3),(4,5),(4,6),(4,7)]  # slot = (constant type, own type)
nv=0
def new():
    global nv; nv+=1; return nv
cl=[]
X=[[[new() for t in range(8)] for c in range(k)] for r in range(k)]
G=[[[new() for c in range(k)] for r in range(k)] for i in range(6)]
for r in range(k):
    for c in range(k):
        cl.append(X[r][c][:])
        for a,b in itertools.combinations(X[r][c],2): cl.append([-a,-b])
        for i,(u,v) in enumerate(SL):
            g=G[i][r][c]; cl.append([-g,X[r][c][u],X[r][c][v]]); cl.append([g,-X[r][c][u]]); cl.append([g,-X[r][c][v]])
for i in range(6):
    for r1,r2 in itertools.combinations(range(k),2):
        for c1,c2 in itertools.combinations(range(k),2):
            cl.append([-G[i][r1][c1],-G[i][r1][c2],-G[i][r2][c1],-G[i][r2][c2]])
def card(lits,lo=None,hi=None):
    global nv
    if hi is not None:
        e=CardEnc.atmost(lits=lits,bound=hi,top_id=nv,encoding=EncType.seqcounter); nv=max(nv,e.nv); cl.extend(e.clauses)
    if lo is not None:
        e=CardEnc.atleast(lits=lits,bound=lo,top_id=nv,encoding=EncType.seqcounter); nv=max(nv,e.nv); cl.extend(e.clauses)
for i in range(6):
    for r in range(k): card([G[i][r][c] for c in range(k)],hi=dmax)
    for c in range(k): card([G[i][r][c] for r in range(k)],hi=dmax)
for r in range(f): card([X[r][c][0] for c in range(k)]+[X[r][c][4] for c in range(k)],lo=5)
for c in range(fp): card([X[r][c][0] for r in range(k)]+[X[r][c][4] for r in range(k)],lo=5)
print('Q',f,fp,'vars',nv,'clauses',len(cl),flush=True)
t=time.time()
with Solver(name=solver,bootstrap_with=cl) as s:
    res=s.solve()
    print('RESULT','SAT' if res else 'UNSAT','%.1fs'%(time.time()-t),flush=True)
    if res:
        m=set(x for x in s.get_model() if x>0)
        A=[[[0]*k for _ in range(k)] for _ in range(3)]
        N=0
        for r in range(k):
            for c in range(k):
                t=[tt for tt in range(8) if X[r][c][tt] in m][0]; N+=t in (0,4)
                for z in range(3): A[z][r][c]=TYPES[t][z]
        print('N',N)
        for z in range(3):
            for r in range(k): print(''.join(map(str,A[z][r])))
            print()
