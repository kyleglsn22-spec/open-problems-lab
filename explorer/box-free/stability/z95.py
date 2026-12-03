"""Do all C4-free (q^2+q) x (q^2+q) 0/1 matrices with Z-1 ones embed in PG(2,q)?

Z = Z_{2,2}(q^2+q, q^2+q) = q^2(q+1) + q^2 (Damasdi-Heger-Szonyi Cor. 3.19, n = q, c = q).
For q = 4: 20 x 20, Z = 96, target 95.  See README.md in this folder for the reduction.

Usage: python3 -I z95.py Q RUN [timeout_s]
  RUN = 1 : some row has degree >= q+2            (plus: maximal, not case A on rows or columns)
  RUN = 2 : all degrees <= q+1, maximal, and some row has >= 2 ones in deficient columns
Both UNSAT  =>  every C4-free piece with Z-1 ones embeds in PG(2,q) (given the hand lemmas in README).
"""
import sys, time, itertools
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.solvers import Solver

def build(q, run):
    N = q * q + q
    Z = q * q * (q + 1) + q * q
    T = Z - 1
    pool = IDPool()
    x = [[pool.id(('x', i, j)) for j in range(N)] for i in range(N)]
    cls = []
    # C4-free
    for i, i2 in itertools.combinations(range(N), 2):
        for j, j2 in itertools.combinations(range(N), 2):
            cls.append([-x[i][j], -x[i][j2], -x[i2][j], -x[i2][j2]])
    allv = [x[i][j] for i in range(N) for j in range(N)]
    cls += CardEnc.atleast(allv, bound=T, vpool=pool, encoding=EncType.seqcounter).clauses
    # maximality: every 0 cell would close a C4
    for i in range(N):
        for j in range(N):
            ors = [x[i][j]]
            for i2 in range(N):
                if i2 == i: continue
                for j2 in range(N):
                    if j2 == j: continue
                    y = pool.id(('m', i, j, i2, j2))
                    cls += [[-y, x[i2][j]], [-y, x[i][j2]], [-y, x[i2][j2]]]
                    ors.append(y)
            cls.append(ors)
    # degree indicators via totalizers: ub[k] true if sum >= k+1 (upward implication)
    def tot(lits):
        t = ITotalizer(lits=lits, ubound=q + 2, top_id=pool.top)
        pool.occupy(pool.top + 1, t.top_id)
        pool.top = t.top_id
        cls.extend(t.cnf.clauses)
        return t.rhs
    rows = [tot([x[i][j] for j in range(N)]) for i in range(N)]
    cols = [tot([x[i][j] for i in range(N)]) for j in range(N)]
    # not case A: at most q^2 - 1 rows (cols) of degree >= q+1
    for R in (rows, cols):
        cls += CardEnc.atmost([r[q] for r in R], bound=q * q - 1, vpool=pool,
                              encoding=EncType.seqcounter).clauses
    if run == 1:
        sel = [pool.id(('s', i)) for i in range(N)]     # s_i -> row i has degree >= q+2
        for i in range(N):
            for c in CardEnc.atleast([x[i][j] for j in range(N)], bound=q + 2, vpool=pool,
                                     encoding=EncType.seqcounter).clauses:
                cls.append(c + [-sel[i]])
        cls.append(sel)
    else:
        for R in (rows, cols):
            for r in R:
                cls.append([-r[q + 1]])                 # all degrees <= q+1
        # deficient column e_j => degree <= q
        e = [pool.id(('e', j)) for j in range(N)]
        for j in range(N):
            cls.append([-e[j], -cols[j][q]])
        ors = []
        for i in range(N):
            for j, j2 in itertools.combinations(range(N), 2):
                z = pool.id(('z', i, j, j2))
                cls += [[-z, x[i][j]], [-z, x[i][j2]], [-z, e[j]], [-z, e[j2]]]
                ors.append(z)
        cls.append(ors)
    # double-lex symmetry breaking: rows and columns lexicographically non-increasing
    def lex_ge(a, b):  # a >=lex b
        eq_prev = None
        for k in range(len(a)):
            # if prefix equal then a[k] >= b[k]
            c = [a[k], -b[k]]
            if eq_prev is not None: c.append(-eq_prev)
            cls.append(c)
            eq = pool.id(('eq', id(a), id(b), k))
            # eq -> prefix equal and a[k]==b[k]
            if eq_prev is not None: cls.append([-eq, eq_prev])
            cls.extend([[-eq, -a[k], b[k]], [-eq, a[k], -b[k]]])
            # (prefix eq & a[k]==b[k]) -> eq
            base = [] if eq_prev is None else [-eq_prev]
            cls.append(base + [-a[k], -b[k], eq])
            cls.append(base + [a[k], b[k], eq])
            eq_prev = eq
    for i in range(N - 1):
        lex_ge(x[i], x[i + 1])
    colv = [[x[i][j] for i in range(N)] for j in range(N)]
    for j in range(N - 1):
        lex_ge(colv[j], colv[j + 1])
    return N, x, cls

def main():
    q, run = int(sys.argv[1]), int(sys.argv[2])
    tl = float(sys.argv[3]) if len(sys.argv) > 3 else None
    N, x, cls = build(q, run)
    t0 = time.time()
    with Solver(name='cadical195', bootstrap_with=cls) as s:
        if tl:
            import threading
            timer = threading.Timer(tl, lambda: s.interrupt()); timer.start()
            res = s.solve_limited(expect_interrupt=True); timer.cancel()
        else:
            res = s.solve()
        dt = time.time() - t0
        print(f"q={q} run={run} clauses={len(cls)} result={'SAT' if res else ('UNSAT' if res is False else 'TIMEOUT')} time={dt:.1f}s", flush=True)
        if res:
            m = set(v for v in s.get_model() if v > 0)
            for i in range(N):
                print(''.join('1' if x[i][j] in m else '0' for j in range(N)))
main()
