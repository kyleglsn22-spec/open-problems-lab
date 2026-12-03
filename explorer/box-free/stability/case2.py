"""Case II of the cap-19 reduction with one slot pinned to a BF-9 piece.

Three slices A0, A1, A2 of an N x N grid (N = q^2+q). Every one of the six slot matrices
(colour 1: A_s*A_t, colour 0: (1-A_s)*(1-A_t)) is C4-free with exactly Z-1 ones. By BF-9 each is one
of 4 plane pieces up to row/column relabelling; by relabelling slices, colours, rows and columns we may
assume the colour-1 slot of (A0, A1) equals representative TYPE from pg.py exactly.
Redundant constraints added: every slot row/column degree <= q+1 (BF-9 Lemma 2), each slice has N^2/2 ones.
Usage: python3 -I case2.py Q TYPE [timeout_s]   (TYPE = 0..3, see pg.py)
"""
import sys, itertools, time, threading
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pg import pieces

q, typ = int(sys.argv[1]), int(sys.argv[2]); tl = float(sys.argv[3]) if len(sys.argv) > 3 else None
ps, _, _ = pieces(q); name, E = ps[typ]
N = q * q + q; Zm1 = q ** 3 + 2 * q * q - 1
pool = IDPool(); cls = []
A = [[[pool.id(('a', t, i, j)) for j in range(N)] for i in range(N)] for t in range(3)]
def card(lits, b, kind):
    f = {'eq': CardEnc.equals, 'le': CardEnc.atmost}[kind](lits, bound=b, vpool=pool, encoding=EncType.seqcounter)
    cls.extend(f.clauses)
PR = list(itertools.combinations(range(N), 2))
for (s, t) in [(0, 1), (0, 2), (1, 2)]:
    for sg in (1, -1):
        for (x1, x2) in PR:
            for (y1, y2) in PR:
                cls.append([-sg * A[w][x][y] for w in (s, t) for x in (x1, x2) for y in (y1, y2)])
        S = [[pool.id(('s', s, t, sg, i, j)) for j in range(N)] for i in range(N)]
        for i in range(N):
            for j in range(N):
                a, b, z = sg * A[s][i][j], sg * A[t][i][j], S[i][j]
                cls.extend([[-z, a], [-z, b], [z, -a, -b]])
        card([S[i][j] for i in range(N) for j in range(N)], Zm1, 'eq')
        for i in range(N):
            card(S[i], q + 1, 'le'); card([S[r][i] for r in range(N)], q + 1, 'le')
for t in range(3):
    card([A[t][i][j] for i in range(N) for j in range(N)], N * N // 2, 'eq')
# pin colour-1 slot of (A0, A1) to E
for i in range(N):
    for j in range(N):
        if E[i][j]: cls.extend([[A[0][i][j]], [A[1][i][j]]])
        else: cls.append([-A[0][i][j], -A[1][i][j]])
t0 = time.time()
with Solver(name='cadical195', bootstrap_with=cls) as s:
    if tl:
        tm = threading.Timer(tl, s.interrupt); tm.start(); r = s.solve_limited(expect_interrupt=True); tm.cancel()
    else:
        r = s.solve()
    print(f"q={q} type={typ}:{name} clauses={len(cls)} result={'SAT' if r else ('UNSAT' if r is False else 'TIMEOUT')} time={time.time()-t0:.1f}s", flush=True)
    if r:
        m = set(v for v in s.get_model() if v > 0)
        for t in range(3):
            print('slice', t)
            for i in range(N): print(''.join('1' if A[t][i][j] in m else '0' for j in range(N)))
