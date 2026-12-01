#!/usr/bin/env python3
"""One-axis doubling ("complement-closed stack") search for Alm-Miller Problem 3.

Find L base layers (a x b, 2 colours) whose monochromatic-rectangle POSITIONS
(colour ignored) are pairwise disjoint. Stacking them with their colour-flipped
copies gives a box-free a x b x 2L grid. For (5,7), L = 26 would give N(5,7) = 52
(the layer bound), against the Alm-Miller conjecture N(5,7) = 50.

Usage:
  python3 -I brick.py selftest
  python3 -I brick.py run --rep K [--layers 26] [--secs 4500] --log FILE
--rep K fixes layer 0 to the K-th of the 6 symmetry classes of 5x7 layers with
exactly 8 monochromatic rectangles (rows x columns x colour flip), see REPS.
"""
import sys, itertools, json, time, argparse
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

# 6 orbit representatives (rows as 7-bit ints) of 5x7 layers with exactly 8
# monochromatic rectangles; orbit sizes 1209600,1209600,604800,604800,604800,151200
# (total 4,384,800 layers incl. complements); each rep has row 0, column 0 = colour 0.
# rho(5,7) = 8: no layer has 7.
REPS = [(22,108,75,113,25),(56,86,89,35,14),(46,76,53,114,11),
        (88,85,41,50,14),(90,28,105,7,100),(78,67,114,25,37)]

def positions(a,b):
    return [(r,s) for r in itertools.combinations(range(a),2) for s in itertools.combinations(range(b),2)]

def mono_count(layer,a,b):
    return sum(1 for (r1,r2),(c1,c2) in positions(a,b)
               if len({layer[r1][c1],layer[r1][c2],layer[r2][c1],layer[r2][c2]})==1)

def verify(full,a,b):
    bad=0
    for (r1,r2),(c1,c2) in positions(a,b):
        for z1,z2 in itertools.combinations(range(len(full)),2):
            if len({full[z][r][c] for z in (z1,z2) for r in (r1,r2) for c in (c1,c2)})==1: bad+=1
    return bad

def build(a,b,L,rho,fix0=None):
    pool=IDPool(); X=lambda l,i,j: pool.id(('x',l,i,j)); M=lambda l,p: pool.id(('m',l,p))
    pos=positions(a,b); cl=[]
    for l in range(L):
        cl.append([-X(l,0,0)])                     # colour-flip symmetry
        for p,((r1,r2),(c1,c2)) in enumerate(pos):
            cs=[X(l,r1,c1),X(l,r1,c2),X(l,r2,c1),X(l,r2,c2)]; m=M(l,p)
            cl.append([-v for v in cs]+[m]); cl.append(cs+[m])
            # m -> mono (exact indicator): m -> all equal
            for u,v in itertools.combinations(cs,2):
                cl.append([-m,-u,v]); cl.append([-m,u,-v])
        cl+=CardEnc.atmost([M(l,p) for p in range(len(pos))],rho,vpool=pool,encoding=EncType.seqcounter).clauses
    for p in range(len(pos)):
        cl+=CardEnc.atmost([M(l,p) for l in range(L)],1,vpool=pool,encoding=EncType.seqcounter).clauses
    if fix0 is not None:
        for i,row in enumerate(fix0):
            for j in range(b):
                cl.append([X(0,i,j) if (row>>j)&1 else -X(0,i,j)])
    return pool,X,cl

def _child(a,b,L,rho,fix0,q):
    pool,X,cl=build(a,b,L,rho,fix0)
    s=Cadical153(bootstrap_with=cl)
    if not s.solve(): q.put(None); return
    m=set(v for v in s.get_model() if v>0)
    q.put([[[1 if X(l,i,j) in m else 0 for j in range(b)] for i in range(a)] for l in range(L)])

def solve(a,b,L,rho,fix0,secs):
    import multiprocessing as mp
    q=mp.Queue(); p=mp.Process(target=_child,args=(a,b,L,rho,fix0,q)); t=time.time(); p.start()
    try: layers=q.get(timeout=secs); got=True
    except Exception: got=False
    dt=round(time.time()-t,1)
    if not got: p.terminate(); p.join(); return 'TIMEOUT',dt,None
    p.join()
    if layers is None: return 'UNSAT',dt,None
    full=layers+[[[1-v for v in row] for row in ly] for ly in layers]
    return 'SAT',dt,full

def main():
    ap=argparse.ArgumentParser(); ap.add_argument('cmd')
    ap.add_argument('--rep',type=int); ap.add_argument('--layers',type=int,default=26)
    ap.add_argument('--secs',type=float,default=4500); ap.add_argument('--log')
    A=ap.parse_args()
    if A.cmd=='selftest':
        for R in REPS:
            lay=[[(r>>j)&1 for j in range(7)] for r in R]; assert mono_count(lay,5,7)==8
        st,dt,full=solve(5,5,50,2,None,300)      # Alm-Miller 5x5x100 (layer bound)
        assert st=='SAT' and len(full)==100 and verify(full,5,5)==0, st
        st,dt,full=solve(5,7,4,8,REPS[0],60)
        assert st=='SAT' and verify(full,5,7)==0
        print('selftest ok'); return
    st,dt,full=solve(5,7,A.layers,8,REPS[A.rep],A.secs)
    out={'problem':'Alm-Miller N(5,7), complement-closed stack','rep':A.rep,'rep_rows':REPS[A.rep],
         'base_layers':A.layers,'stack_height':2*A.layers,'status':st,'secs':dt,'limit_secs':A.secs}
    if full is not None:
        out['mono_boxes']=verify(full,5,7); out['stack']=full
        print(f'HIT: box-free 5x7x{len(full)} found, mono boxes = {out["mono_boxes"]}')
    print(json.dumps({k:v for k,v in out.items() if k!='stack'}))
    if A.log: json.dump(out,open(A.log,'w'))
if __name__=='__main__': main()
