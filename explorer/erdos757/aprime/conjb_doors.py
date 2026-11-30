"""Conjecture B notes (CONJB.md), Parts II and III: a(D) = W - 9*tau(D) for F7 (W = 26) and Q8 (W = 30), where tau(D) is
the least transversal containing the door set D (centre of F7 / twins of Q8 excluded from D). usage: python3 conjb_doors.py
"""
import collections
from itertools import combinations
from pysat.solvers import Minisat22
from pysat.card import CardEnc


def tau_with(n, E, D):
    for t in range(len(D), n + 1):
        cnf = CardEnc.atmost(list(range(1, n + 1)), bound=t, top_id=n)
        s = Minisat22(bootstrap_with=cnf.clauses)
        for e in E: s.add_clause([v + 1 for v in e])
        for v in D: s.add_clause([v + 1])
        if s.solve(): return t


F7 = [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5), (2, 4, 6)]
Q8 = [(0, 3, 5), (0, 4, 6), (1, 4, 5), (1, 6, 7), (2, 3, 6), (2, 5, 7)]
for name, E, n, W, special in [("F7", F7, 7, 26, [0]), ("Q8", Q8, 8, 30, [5, 6])]:
    tab = collections.Counter()
    pts = [v for v in range(n) if v not in special]
    for r in range(4):
        for D in combinations(pts, r): tab[(r, W - 9 * tau_with(n, E, D))] += 1
    print(name, "tau", tau_with(n, E, ()), "| (|D|, a(D)): count ->", dict(sorted(tab.items())))
