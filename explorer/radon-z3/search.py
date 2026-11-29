"""Search for Radon-free sets of N integer points in Z^d (d = 3), by simulated annealing.

score(X) = number of integral Radon points of X (exact, see radon.py). A set with score 0 is Radon-free.
An 11-point Radon-free set in Z^3 would prove r(Z^3) >= 12 (known: 11 <= r(Z^3) <= 17).

Usage:
  python3 -I search.py selftest
  python3 -I search.py chunk --chunk K --out logs/chunk_K.jsonl     # chunks defined in CHUNKS below
Each seed writes one JSON line; re-running a chunk skips seeds already in the output file (resumable).
"""
import sys, os, json, time, random, math, argparse
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from radon import radon_points
VERSION = "radon-z3-search v1 (2026-11-29)"

# chunk k: (N, box B, layers L or 0 for free, seeds [s0, s1), seconds per seed)
CHUNKS = []
for L in (3, 4, 0):   # L = 2 is useless for N = 11: each lattice plane holds at most 5 (r(Z^2) = 6)
    for B in (6, 8, 10):
        for part in range(2):
            CHUNKS.append(dict(N=11, B=B, L=L, s0=1000*len(CHUNKS)+0, s1=1000*len(CHUNKS)+12, secs=420))

def anneal(N, B, L, seed, secs):
    rng = random.Random(seed)
    zmax = (L - 1) if L else B
    def rnd():
        return [rng.randint(0, B), rng.randint(0, B), rng.randint(0, zmax)]
    X = []
    while len(X) < N:
        p = rnd()
        if p not in X: X.append(p)
    cur = len(radon_points(X)); best = cur; bestX = [list(p) for p in X]
    T = 2.0; t0 = time.time(); it = 0
    while time.time() - t0 < secs and cur > 0:
        it += 1
        i = rng.randrange(N); old = X[i]
        if rng.random() < 0.2: new = rnd()
        else:
            new = list(old); new[rng.randrange(3)] += rng.choice([-1, 1])
        if new in X or min(new) < 0 or max(new[:2]) > B or new[2] > zmax: continue
        X[i] = new; s = len(radon_points(X))
        if s <= cur or rng.random() < math.exp((cur - s) / T): cur = s
        else: X[i] = old
        if cur < best: best = cur; bestX = [list(p) for p in X]
        T = max(0.15, T * 0.9995)
    return dict(N=N, B=B, L=L, seed=seed, best=best, iters=it, secs=round(time.time()-t0, 1),
                found=(best == 0), X=sorted(bestX))

def selftest():
    t = time.time()
    # unit cube is Radon-free; 4 corners of a 2x2 square are not (centre); a non-convex set is not
    assert radon_points([[x, y, z] for x in (0, 1) for y in (0, 1) for z in (0, 1)]) == []
    assert len(radon_points([[0, 0, 0], [2, 0, 0], [0, 2, 0], [2, 2, 0]])) == 1
    assert len(radon_points([[0, 0, 0], [1, 0, 0], [2, 0, 0]])) == 1
    # a known 10-point Radon-free set (found by this script, two adjacent planes y = 3, 4)
    W = [[0,3,3],[1,4,6],[2,3,2],[2,4,1],[3,3,6],[4,3,2],[4,4,0],[5,3,4],[5,4,2],[6,4,0]]
    assert radon_points(W) == []
    assert len(radon_points(W + [[3, 3, 3]])) > 0
    r = anneal(10, 6, 2, 7, 60)
    print('SELFTEST PASS', VERSION, f'{time.time()-t:.1f}s', 'anneal10:', r['best'])

if __name__ == '__main__':
    if len(sys.argv) > 1 and sys.argv[1] == 'selftest': selftest(); sys.exit()
    ap = argparse.ArgumentParser(); ap.add_argument('mode'); ap.add_argument('--chunk', type=int, required=True)
    ap.add_argument('--out', required=True); a = ap.parse_args()
    c = CHUNKS[a.chunk]; done = set()
    if os.path.exists(a.out):
        for line in open(a.out):
            try: done.add(json.loads(line)['seed'])
            except Exception: pass
    for s in range(c['s0'], c['s1']):
        if s in done: continue
        r = anneal(c['N'], c['B'], c['L'], s, c['secs']); r['version'] = VERSION; r['chunk'] = a.chunk
        with open(a.out, 'a') as f: f.write(json.dumps(r) + '\n')
        print(('FOUND ' if r['found'] else '') + f"seed {s} best {r['best']} iters {r['iters']}", flush=True)
    print('CHUNK', a.chunk, 'done', len(range(c['s0'], c['s1'])), 'seeds')
