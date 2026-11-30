"""CONJB.md case (A) data: one-point extensions of the Q8-free slack-1 classes of a near-tight cell (n,m,tau) of M.
For each M with maximum degree 3, every choice of three disjoint non-adjacent pairs covering all degree-1 points:
does tau rise when a new point r is joined to the pairs; if so, is M + r a circuit; and does some M + r - g lie in Q.
usage: python3 conjb_caseA.py 19,16,8   (20-point case (A); about 15 minutes)
"""
import gzip,collections,sys,itertools
from itertools import combinations
import os; HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE)
from aprime_core import H, has_q8, has_f7, alpha, indep_at_least
from ortools.sat.python import cp_model
NT=os.path.join(HERE,'..','tight','results','near_tight_classes.log.gz')
cell=tuple(map(int,sys.argv[1].split(',')))  # n,m,tau of M
def classes():
    seen=set()
    for line in gzip.open(NT,'rt'):
        if not line.startswith('CLASS'): continue
        head,rest=line.split(')',1); n,m,t=map(int,head.split('(')[1].split(','))
        if (n,m,t)!=cell: continue
        E=tuple(sorted(tuple(map(int,x.split('.'))) for x in rest.split() if x.count('.')==2 and x[0].isdigit()))
        if (n,E) in seen: continue
        seen.add((n,E)); yield n,E
def proper_violation(n,E):
    md=cp_model.CpModel(); y=[md.NewBoolVar('') for v in range(n)]; z=[md.NewBoolVar('') for e in E]
    for i,e in enumerate(E):
        for v in e: md.AddImplication(z[i],y[v])
    md.Add(sum(y)>=3); md.Add(sum(y)<=n-1); md.Maximize(sum(z)-sum(y))
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=60; s.Solve(md)
    return s.ObjectiveValue()>=-1
st=collections.Counter(); found=[]
for n,E in classes():
    h=H(n)
    for e in E: h.add(e)
    if has_q8(h): st['Q8']+=1; continue
    deg=collections.Counter(v for e in E for v in e)
    if max(deg.values())>3: st['deg4+']+=1; continue
    st['candidates']+=1
    a=alpha(n,E); tau=n-a
    defi=[v for v in range(n) if deg[v]<3]
    must=[v for v in range(n) if deg[v]==1]
    adj={frozenset(p) for e in E for p in combinations(e,2)}
    pairs=[p for p in combinations(defi,2) if frozenset(p) not in adj]
    for P in combinations(pairs,3):
        pts=set(sum(P,()))
        if len(pts)!=6 or not set(must)<=pts: continue
        st['choices']+=1
        v=n; Z=list(E)+[tuple(sorted(p+(v,))) for p in P]
        if n+1-alpha(n+1,Z)!=tau+1: continue
        st['tau rises']+=1
        if proper_violation(n+1,Z): st['not circuit']+=1; continue
        st['circuit']+=1
        for g in Z:
            Zg=[e for e in Z if e!=g]; hh=H(n+1)
            for e in Zg: hh.add(e)
            if not has_q8(hh) and not has_f7(hh):
                st['SURVIVOR']+=1; found.append((E,P,g)); break
print(dict(st)); print(found[:3])
