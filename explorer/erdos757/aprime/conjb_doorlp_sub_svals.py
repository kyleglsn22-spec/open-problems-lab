"""Per-slack feasibility for conjb_doorlp_sub.py (every efx position, every door set, the slacks left after LG).
Prints (copy, efx, doors, slack, feasible). Runs 4 processes, about 25 minutes. usage: python3 conjb_doorlp_sub_svals.py
"""
import sys, itertools
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); sys.argv = ['x']
from multiprocessing import Pool
import conjb_doorlp_sub as T
from conjb_doorlp import F7, Q8, tau_with, subsets, feasible
def job(args):
    name, efx, used, s = args
    E, n, W = (F7, 7, 26) if name == 'F7' else (Q8, 8, 30)
    a = {D: W - 9 * tau_with(n, E, D) for D in subsets(used)}
    ex = T.make_extra(n, E, efx, used)
    def extra2(m, S, C, j, L, Bj):
        ex(m, S, C, j, L, Bj)
        hits = []
        for D in subsets(used):
            U = tuple(i for i in used if i not in D)
            b = m.NewBoolVar(""); m.Add(a[D] + S[j] + len(L) - 9 * C[j, U] == -2).OnlyEnforceIf(b); hits.append(b)
        m.AddBoolOr(hits)
    w = feasible(used, [list(used)], a, tripod=True, lg=True, extra=extra2, fix={0: s})
    return (name, efx, used, s, w is not None)
jobs = []
for name, E, doors, svals in [('F7', F7, [1,2,3,4,5,6], None), ('Q8', Q8, [0,1,2,3,4,7], [7, 16])]:
    for efx in E:
        for t in ([5, 6] if name == 'F7' else [6]):
            for used in itertools.combinations(doors, t):
                ss = svals or ([3, 12] if t == 5 else [1, 2, 10, 11, 19, 20])
                for s in ss: jobs.append((name, efx, used, s))
with Pool(4) as p:
    for r in p.imap(job, jobs): print(r, flush=True)
