"""Erdős #1186 helper chunks: wide multistart over circle colourings (record attempt vs Marquardt's 0.1096440255).

Earlier runs (ms.py, README section 2) tried 138 starts of ANTIPODAL colourings (c(x + 1/2) = 1 - c(x)) with 18 to
62 arcs. This script searches GENERAL colourings, with no symmetry imposed and 20 to 80 arcs, a region nobody has
covered (Marquardt's best is antipodal). Antipodal starts with more than 62 arcs were tried too, but one start took
over 15 minutes, so they are left out. A general start takes about 5 minutes on one core.
Each start: random breakpoints, L-BFGS, then 3 random hops (keep if better). One JSON line per start.

usage:  python3 ms_chunk.py selftest
        python3 ms_chunk.py SEED [STARTS]     -> appends to results/ms2_seed{SEED}.jsonl; resumable (counts lines)
        python3 ms_chunk.py summary FILES...  -> best value per file

A value below 0.10964402 would beat Marquardt's continuum optimum (0.1096440255): post it right away. Such a value
is still a floating-point search value; a record needs a certified grid word (see check_certificate.py) afterwards.
"""
import sys, os, json, time
import numpy as np
from mslib import loc
from rc import density

HERE = os.path.dirname(os.path.abspath(__file__))
MARQ = 0.1096440255
HIT = 0.10964402


def fg_general(x):
    bp = [0.0] + list(np.sort(np.clip(x, 0, 1))) + [1.0]
    return density(0, [(bp, [i % 2 for i in range(len(bp) - 1)])])


def one_start(rng, seed):
    narcs = int(rng.choice(range(20, 81, 2)))
    x = np.sort(rng.dirichlet(np.ones(narcs) * rng.choice([1, 3, 10])).cumsum()[:-1])
    fun, ub, mode = fg_general, 1.0, 'general'
    x, v = loc(fun, x, ub)
    for _ in range(3):
        y = np.sort(np.clip(x + rng.normal(0, 0.004, len(x)), 0, ub)); y, w = loc(fun, y, ub)
        if w < v - 1e-12: x, v = y, w
    return {'seed': seed, 'mode': mode, 'arcs': narcs, 'v': float(v), 'x': [float(t) for t in x]}


def selftest():
    ok = True
    d = json.load(open(os.path.join(HERE, 'marquardt_continuum.json')))
    bp = [0.0] + d['breakpoints_inner'] + [1.0]; col = [int(round(c)) for c in d['values']]
    v = density(0, [(bp, col)]); ok &= abs(v - MARQ) < 1e-9
    print('Marquardt continuum value', v)
    # the same colouring through the general-mode evaluator (first arc colour 0, alternating)
    ok &= col == [i % 2 for i in range(len(col))] or col == [1 - i % 2 for i in range(len(col))]
    w = fg_general(np.array(d['breakpoints_inner'])); ok &= abs(w - MARQ) < 1e-9
    print('general evaluator', w)
    # a perturbed start must come back to his optimum
    rng = np.random.default_rng(1)
    y = np.sort(np.array(d['breakpoints_inner']) + rng.normal(0, 0.002, len(bp) - 2))
    y, u = loc(fg_general, y, 1.0); ok &= u < MARQ + 1e-8
    print('perturbed and re-optimised', u)
    print('SELFTEST', 'PASS' if ok else 'FAIL')
    return ok


def main():
    if sys.argv[1] == 'selftest': sys.exit(0 if selftest() else 1)
    if sys.argv[1] == 'summary':
        for f in sys.argv[2:]:
            R = [json.loads(l) for l in open(f) if l.strip().endswith('}')]
            b = min(R, key=lambda r: r['v'])
            print(os.path.basename(f), 'starts', len(R), 'best', b['v'], b['mode'], b['arcs'], 'HIT' if b['v'] < HIT else '')
        return
    seed = int(sys.argv[1]); starts = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    os.makedirs(os.path.join(HERE, 'results'), exist_ok=True)
    path = os.path.join(HERE, 'results', f'ms2_seed{seed}.jsonl')
    done = [json.loads(l) for l in open(path) if l.strip().endswith('}')] if os.path.exists(path) else []
    if os.path.exists(path):   # drop a torn last line before appending
        good = ''.join(json.dumps(r) + '\n' for r in done)
        open(path, 'w').write(good)
    rng = np.random.default_rng([seed, len(done)])
    best = min([r['v'] for r in done], default=1.0)
    print('RESUME', len(done), 'of', starts, flush=True)
    with open(path, 'a') as out:
        for k in range(len(done), starts):
            t0 = time.time(); r = one_start(rng, seed); r['start'] = k; r['seconds'] = round(time.time() - t0, 1)
            out.write(json.dumps(r) + '\n'); out.flush()
            if r['v'] < best: best = r['v']
            print(k, r['mode'], r['arcs'], r['v'], r['seconds'], 'best', best, 'HIT' if r['v'] < HIT else '', flush=True)
    print('DONE seed', seed, 'starts', starts, 'best', best, 'HIT' if best < HIT else 'no hit')


if __name__ == '__main__':
    main()
