"""Leftover case of README Lemma 5, stated exactly (variant of z95.py run 2).

Rows: exactly q^2+q-q = q^2 ... concretely for (q^2+q) x (q^2+q): every row and column has degree q or q+1,
exactly q+1 rows and q+1 columns have degree q ("deficient"), total q^2(q+1)+q^2-1 ones, C4-free, maximal,
and T = #ones in (deficient rows) x (deficient columns) <= q (README: (3)/(4) <=> T = q+1).
Usage: python3 -I z95b.py Q [timeout_s]
"""
import sys, time, itertools, threading
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

def build(q):
    N = q * q + q; T = q * q * (q + 1) + q * q - 1
    pool = IDPool(); cls = []
    x = [[pool.id(('x', i, j)) for j in range(N)] for i in range(N)]
    for i, i2 in itertools.combinations(range(N), 2):
        for j, j2 in itertools.combinations(range(N), 2):
            cls.append([-x[i][j], -x[i][j2], -x[i2][j], -x[i2][j2]])
    for i in range(N):
        for j in range(N):
            ors = [x[i][j]]
            for i2 in range(N):
                if i2 == i: continue
                for j2 in range(N):
                    if j2 == j: continue
                    y = pool.id(('m', i, j, i2, j2))
                    cls.extend([[-y, x[i2][j]], [-y, x[i][j2]], [-y, x[i2][j2]]]); ors.append(y)
            cls.append(ors)
    def card(lits, bound, kind, guard=None):
        f = (CardEnc.atleast if kind == 'ge' else CardEnc.atmost)(lits, bound=bound, vpool=pool, encoding=EncType.seqcounter)
        for c in f.clauses: cls.append(c + ([guard] if guard is not None else []))
    lines = [[x[i][j] for j in range(N)] for i in range(N)] + [[x[i][j] for i in range(N)] for j in range(N)]
    d = [pool.id(('d', k)) for k in range(2 * N)]   # d -> degree q, not d -> degree q+1
    for k, L in enumerate(lines):
        card(L, q, 'ge'); card(L, q + 1, 'le')
        card(L, q, 'le', guard=-d[k]); card(L, q + 1, 'ge', guard=d[k])
    for part in (d[:N], d[N:]):
        card(part, q + 1, "ge"); card(part, q + 1, "le")
    w = []
    for i in range(N):
        for j in range(N):
            v = pool.id(('w', i, j)); w.append(v)
            cls.append([-x[i][j], -d[i], -d[N + j], v])
    card(w, q, 'le')
    def lex_ge(a, b, tag):
        prev = None
        for k in range(len(a)):
            c = [a[k], -b[k]] + ([-prev] if prev else []); cls.append(c)
            eq = pool.id(('eq', tag, k))
            if prev: cls.append([-eq, prev])
            cls.extend([[-eq, -a[k], b[k]], [-eq, a[k], -b[k]]])
            base = [-prev] if prev else []
            cls.append(base + [-a[k], -b[k], eq]); cls.append(base + [a[k], b[k], eq])
            prev = eq
    for i in range(N - 1): lex_ge(lines[i], lines[i + 1], ('r', i))
    for j in range(N - 1): lex_ge(lines[N + j], lines[N + j + 1], ('c', j))
    return N, x, cls

q = int(sys.argv[1]); tl = float(sys.argv[2]) if len(sys.argv) > 2 else None
N, x, cls = build(q); t0 = time.time()
with Solver(name='cadical195', bootstrap_with=cls) as s:
    if tl:
        tm = threading.Timer(tl, s.interrupt); tm.start(); r = s.solve_limited(expect_interrupt=True); tm.cancel()
    else:
        r = s.solve()
    print(f"q={q} variant=b clauses={len(cls)} result={'SAT' if r else ('UNSAT' if r is False else 'TIMEOUT')} time={time.time()-t0:.1f}s", flush=True)
    if r:
        m = set(v for v in s.get_model() if v > 0)
        for i in range(N): print(''.join('1' if x[i][j] in m else '0' for j in range(N)))
