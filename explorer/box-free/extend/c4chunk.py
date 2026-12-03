#!/usr/bin/env python3
"""Conjecture C4 (README.md, section "The corner column"), cube-and-conquer.

For every affine-box-free g on [8]x[8]x[4]: the 16x16x4 colouring g(x mod 8, y mod 8, z) + [x>=8] + [y>=8] has no
extension by a new x-slice, a new y-slice and a corner column K == 0.  (K == 1 follows by complementing g.)
C4 holds iff every cube below is UNSAT.

Sound symmetry breaking (README): g(r,0,0) = g(0,s,0) = 0, double-lex rows r = 1..7 / columns s = 1..7 of the
entry matrix (g(r,s,z))_z.  Cubes fix the 9 bits g(r,s,0), 1 <= r,s <= 3 (512 cubes; cubes violating the lex order
on those bits are answered UNSAT at once by the solver).

  python3 c4chunk.py selftest
  python3 c4chunk.py chunk --id J --log ../logs/c4-chunk-J.jsonl     # cubes 8J .. 8J+7, J = 0..63
"""
import sys, itertools, time, json, argparse, os
from pysat.solvers import Cadical153
VERSION = 'box-free/c4chunk.py v1'
k = 8
NCUBE = 512
PER_CHUNK = 8

def build(d=4, pat=None, sb=True):
    pat = pat or '0' * d
    gv = lambda x, y, z: 1 + (x * k + y) * d + z
    nv = [k * k * d]; extra = {}
    def new():
        nv[0] += 1; return nv[0]
    def lit(x, y, z):
        if x < 16 and y < 16:
            v = gv(x % k, y % k, z); return -v if ((x >= k) ^ (y >= k)) else v
        if (x, y, z) not in extra: extra[(x, y, z)] = new()
        return extra[(x, y, z)]
    cls = set()
    for xs in itertools.combinations(range(17), 2):
        for ys in itertools.combinations(range(17), 2):
            for zs in itertools.combinations(range(d), 2):
                L = [lit(x, y, z) for x in xs for y in ys for z in zs]
                for s in (1, -1):
                    c = frozenset(s * l for l in L)
                    if not any(-u in c for u in c): cls.add(c)
    PAT = [[a ^ (b * i) ^ (c * j) ^ (e * l) for i in (0, 1) for j in (0, 1) for l in (0, 1)]
           for a, b, c, e in itertools.product((0, 1), repeat=4)]
    for xs in itertools.combinations(range(k), 2):
        for ys in itertools.combinations(range(k), 2):
            for zs in itertools.combinations(range(d), 2):
                L = [gv(x, y, z) for x in xs for y in ys for z in zs]
                for p in PAT: cls.add(frozenset((-l if q else l) for l, q in zip(L, p)))
    cls = [list(c) for c in cls]
    for z in range(d):
        v = lit(16, 16, z); cls.append([v if pat[z] == '1' else -v])
    if sb:
        for r in range(k): cls.append([-gv(r, 0, 0)])
        for s in range(1, k): cls.append([-gv(0, s, 0)])
        def lex_le(A, B):
            eq = None
            for a, b in zip(A, B):
                if eq is None:
                    cls.append([-a, b]); e = new(); cls.extend([[-e, -a, b], [-e, a, -b], [e, a, b], [e, -a, -b]])
                else:
                    cls.append([-eq, -a, b]); e = new()
                    cls.extend([[-e, eq], [-e, -a, b], [-e, a, -b], [e, -eq, a, b], [e, -eq, -a, -b]])
                eq = e
        row = lambda r: [gv(r, s, z) for s in range(k) for z in range(d)]
        col = lambda s: [gv(r, s, z) for r in range(k) for z in range(d)]
        for r in range(1, k - 1): lex_le(row(r), row(r + 1))
        for s in range(1, k - 1): lex_le(col(s), col(s + 1))
    return cls, gv

def cube_assumptions(i, gv):
    bits = [(r, s) for r in (1, 2, 3) for s in (1, 2, 3)]
    return [gv(r, s, 0) if (i >> t) & 1 else -gv(r, s, 0) for t, (r, s) in enumerate(bits)]

def selftest():
    # 3 layers with K constant is SAT (README), so the encoding must find a solution here.
    for d, pat in ((3, '000'),):
        cls, _ = build(d, pat)
        r = Cadical153(bootstrap_with=cls).solve()
        print('selftest d=%d K=%s ->' % (d, pat), 'SAT' if r else 'UNSAT'); assert r
    print('selftest OK', VERSION)

def run_chunk(j, log, limit):
    done = set()
    if os.path.exists(log):
        for line in open(log):
            done.add(json.loads(line)['cube'])
    cls, gv = build()
    S = Cadical153(bootstrap_with=cls)
    for i in range(PER_CHUNK * j, PER_CHUNK * j + PER_CHUNK):
        if i in done: continue
        t = time.time()
        if limit:
            S.conf_budget(limit); r = S.solve_limited(assumptions=cube_assumptions(i, gv))
        else:
            r = S.solve(assumptions=cube_assumptions(i, gv))
        res = {None: 'TIMEOUT', True: 'SAT', False: 'UNSAT'}[r]
        rec = {'version': VERSION, 'chunk': j, 'cube': i, 'result': res, 'secs': round(time.time() - t, 1)}
        if r: rec['model_g'] = [v for v in S.get_model()[:k * k * 4]]
        with open(log, 'a') as fh: fh.write(json.dumps(rec) + '\n')
        print(json.dumps({x: rec[x] for x in ('cube', 'result', 'secs')}), flush=True)

if __name__ == '__main__':
    ap = argparse.ArgumentParser(); ap.add_argument('mode'); ap.add_argument('--id', type=int)
    ap.add_argument('--log'); ap.add_argument('--conflicts', type=int, default=0)
    a = ap.parse_args()
    if a.mode == 'selftest': selftest()
    else: run_chunk(a.id, a.log, a.conflicts)
