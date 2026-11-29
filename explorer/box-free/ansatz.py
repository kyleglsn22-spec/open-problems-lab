#!/usr/bin/env python3
"""Symmetric-ansatz SAT search for box-free 2-colourings of the n-cube (helper chunks). Version 1.

A spec names a symmetry group; the colouring must be invariant under it (or swap colours, for generators with
flip = 1).  Labels 0..q-1 form Z_q, labels q..n-1 are fixed points.  Spec fields (comma separated):
  n, q          cube side and cyclic part (n - q fixed points)
  shift         diagonal shift (x,y,z) -> (x+s, y+s, z+s) on Z_q (s = 1: all of Z_q; s = 2: index-2 subgroup...)
  tflip         1 = the shift also swaps the two colours
  H             multipliers mod q acting diagonally, '+'-separated (1 = none)
  rot           1 = invariant under (x,y,z) -> (y,z,x)
  neg           none | fix0 | fix1 | free0 | free1: x -> -x (fix) or x -> -1-x (free) on Z_q, with colour flip 0/1
Each spec is solved by CaDiCaL (gsat.py).  Result: SAT (a box-free colouring, re-checked box by box and saved),
UNSAT (no colouring with this symmetry), INCONSISTENT (the group forces a cell to equal its own complement), or
TIMEOUT (wall-clock cap reached; a real result too, report it).

  python3 ansatz.py selftest
  python3 ansatz.py chunk --id 3 --log logs/chunk-3.jsonl [--cap 4500]
  python3 ansatz.py spec "n=12,q=12,shift=1,tflip=0,H=1,rot=0,neg=none" --cap 600

A chunk is a fixed list of specs (CHUNKS below).  Re-running a chunk skips specs already in its log.
"""
import sys, os, json, time, argparse, multiprocessing as mp
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gsat import solve, check
VERSION = 'box-free/ansatz.py v1'


def parse(spec):
    d = dict(kv.split('=') for kv in spec.split(','))
    return dict(n=int(d['n']), q=int(d['q']), shift=int(d.get('shift', 1)), tflip=int(d.get('tflip', 0)),
                H=[int(u) for u in d.get('H', '1').split('+')], rot=int(d.get('rot', 0)), neg=d.get('neg', 'none'))


def gens(p):
    n, q = p['n'], p['q']
    lift = lambda f: (lambda a: f(a) if a < q else a)
    g = []
    sh = lift(lambda a: (a + p['shift']) % q)
    g.append(lambda x, y, z: ((sh(x), sh(y), sh(z)), p['tflip']))
    for u in p['H']:
        if u != 1:
            mu = lift(lambda a, u=u: (u * a) % q)
            g.append(lambda x, y, z, mu=mu: ((mu(x), mu(y), mu(z)), 0))
    if p['rot']:
        g.append(lambda x, y, z: ((y, z, x), 0))
    if p['neg'] != 'none':
        kind, fl = p['neg'][:-1], int(p['neg'][-1])
        ng = lift((lambda a: (-a) % q) if kind == 'fix' else (lambda a: (-1 - a) % q))
        g.append(lambda x, y, z, ng=ng, fl=fl: ((ng(x), ng(y), ng(z)), fl))
    return g


def _work(spec, out):
    p = parse(spec)
    r = solve(p['n'], gens(p))
    out.put((r[0], r[1], r[2], r[3]))


def run_spec(spec, cap):
    t = time.time()
    q = mp.Queue(); pr = mp.Process(target=_work, args=(spec, q)); pr.start()
    pr.join(cap)
    if pr.is_alive():
        pr.terminate(); pr.join()
        return {'spec': spec, 'result': 'TIMEOUT', 'secs': round(time.time() - t, 1), 'version': VERSION}
    res, nv, ncl, col = q.get()
    rec = {'spec': spec, 'result': res, 'vars': nv, 'clauses': ncl, 'secs': round(time.time() - t, 1), 'version': VERSION}
    if res == 'SAT':
        assert check(col), 'colouring has a monochromatic box'
        rec['colouring'] = [''.join(str(v) for row in plane for v in row) for plane in col]
    return rec


def S(**k):
    base = dict(shift=1, tflip=0, H='1', rot=0, neg='none'); base.update(k)
    return ','.join(f'{a}={base[a]}' for a in ('n', 'q', 'shift', 'tflip', 'H', 'rot', 'neg'))

# Chunks: specs that did not finish within a few minutes on our 4-core machine (or were not run).
CHUNKS = {
    0: [S(n=12, q=12), S(n=12, q=12, neg='fix0')],
    1: [S(n=12, q=12, tflip=1), S(n=12, q=12, tflip=1, neg='free1')],
    2: [S(n=12, q=11), S(n=12, q=11, H='10')],
    3: [S(n=12, q=10, rot=0), S(n=12, q=10, H='3', rot=1)],
    4: [S(n=12, q=12, shift=2, rot=1), S(n=12, q=12, shift=2, H='5', rot=1)],
    5: [S(n=12, q=12, shift=3, rot=1), S(n=12, q=12, shift=2, H='7', rot=1)],
    6: [S(n=13, q=13), S(n=13, q=13, neg='fix0')],
    7: [S(n=13, q=13, H='12'), S(n=13, q=13, H='3+9', rot=0, neg='fix0')],
}


def selftest():
    t = time.time()
    r = run_spec(S(n=11, q=11, H='3+4+5+9', rot=1), 120)
    assert r['result'] == 'SAT' and r['vars'] == 9, r
    r = run_spec(S(n=11, q=11, H='2+3+4+5+6+7+8+9+10', rot=1), 120)
    assert r['result'] == 'UNSAT', r
    r = run_spec(S(n=12, q=12, H='5', rot=1), 120)
    assert r['result'] == 'UNSAT', r
    r = run_spec(S(n=10, q=10), 120)
    assert r['result'] == 'SAT', r
    print('SELFTEST PASS', VERSION, f'{time.time()-t:.1f}s')


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('mode', choices=['selftest', 'chunk', 'spec', 'list'])
    ap.add_argument('arg', nargs='?'); ap.add_argument('--id', type=int); ap.add_argument('--log')
    ap.add_argument('--cap', type=float, default=4500)
    a = ap.parse_args()
    if a.mode == 'selftest': selftest()
    elif a.mode == 'list':
        for k, v in CHUNKS.items(): print(k, v)
    elif a.mode == 'spec':
        rec = run_spec(a.arg, a.cap)
        if a.log:
            with open(a.log, 'a') as f: f.write(json.dumps(rec) + '\n')
        print(json.dumps({k: v for k, v in rec.items() if k != 'colouring'}), flush=True)
    else:
        specs = CHUNKS[a.id]; done = set()
        if a.log and os.path.exists(a.log):
            done = {json.loads(l)['spec'] for l in open(a.log) if l.strip()}
        per = a.cap / max(1, len([s for s in specs if s not in done]))
        for sp in specs:
            if sp in done: continue
            rec = run_spec(sp, per); rec['chunk'] = a.id
            if a.log:
                with open(a.log, 'a') as f: f.write(json.dumps(rec) + '\n')
            print(json.dumps({k: v for k, v in rec.items() if k != 'colouring'}), flush=True)
            if rec['result'] == 'SAT': print('HIT: box-free colouring found. Stop and post it in the issue.'); break
