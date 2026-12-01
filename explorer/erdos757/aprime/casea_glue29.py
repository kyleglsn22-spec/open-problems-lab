"""Notes 757-HC1 follow-up: try to build hard 29-point circuits by gluing (extremal 20-point circuit minus a degree-3
point) + (11-point circuit minus a door) + 4 new edges joining the 15 degree slots across the two sides.
usage: python3 casea_glue29.py seed tries"""
import sys,random,ast,collections
import os; HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE)
from conjb_caseA_anneal import ok, tau_count
from ortools.sat.python import cp_model
def tau(n,E):
    m=cp_model.CpModel(); x=[m.NewBoolVar('') for _ in range(n)]
    for e in E: m.AddBoolOr([x[v] for v in e])
    m.Minimize(sum(x)); s=cp_model.CpSolver(); s.parameters.num_workers=1; s.Solve(m); return int(s.ObjectiveValue())
A=os.path.join(HERE,'results','casea')+'/'
Z20=[ast.literal_eval(l) for l in open(A+'circ20_extremal.txt')]
Z11=[ast.literal_eval(l) for l in open(A+'circ11_rand_s21.txt')]
rng=random.Random(int(sys.argv[1])); tries=int(sys.argv[2])
hist=collections.Counter(); found=0
for t in range(tries):
    E1=list(rng.choice(Z20)); E2=list(rng.choice(Z11))
    deg1=collections.Counter(v for e in E1 for v in e); deg2=collections.Counter(v for e in E2 for v in e)
    v=rng.choice([p for p in range(20) if deg1[p]==3]); d=rng.choice([p for p in range(11) if deg2[p]==2])
    F1=[e for e in E1 if v not in e]; F2=[e for e in E2 if d not in e]
    m1={p:i for i,p in enumerate([p for p in range(20) if p!=v])}; m2={p:19+i for i,p in enumerate([p for p in range(11) if p!=d])}
    E=[tuple(m1[x] for x in e) for e in F1]+[tuple(m2[x] for x in e) for e in F2]
    deg=collections.Counter(x for e in E for x in e)
    slots=[p for p in range(29) if deg[p]<3 for _ in range(3-deg[p])]
    if len(slots)!=15: continue
    for _ in range(30):
        rng.shuffle(slots); S=slots[:12]
        new=[tuple(sorted(S[3*i:3*i+3])) for i in range(4)]
        if any(len(set(e))<3 for e in new): continue
        # require each new edge to touch both sides
        if not all(min(e)<19<=max(e) for e in new): continue
        EE=E+new
        if not ok(29,EE): continue
        tt=tau(29,EE); hist[tt]+=1
        if tt>=12: found+=1; print('TAU',tt,sorted(EE),flush=True)
        break
print('hist',sorted(hist.items()),'found',found)
