"""Adversary inside the saturated family: minimise the number of improving (2,0) hub-pair removals, then test LOC(2,2) at X."""
import random, sys, itertools, time
sys.path.insert(0, '.')
from lib import *
from stuck38 import build

def bad_pairs(E, X, v0):
    c = 0
    for x, y in itertools.combinations(X, 2):
        if val(E, set(X) - {x, y}) > v0: c += 1
    return c

k = int(sys.argv[1]); seed = int(sys.argv[2]); steps = int(sys.argv[3]); rng = random.Random(seed)
while True:
    r = build(k, rng)
    if r is None: continue
    n, E, X = r
    if pebble_circuit(n, list(E)) and not has_f7_q8(n, list(E)): break
h = len(X); v0 = val(E, X); cur = bad_pairs(E, X, v0); t0 = time.time()
print('start bad (2,0) pairs', cur, 'val', v0, flush=True)
hubE = [i for i, e in enumerate(E) if min(e) < h]
for step in range(steps):
    if cur == 0: break
    i, j = rng.sample(hubE, 2); a = rng.randrange(1, 3); b = rng.randrange(1, 3)
    ei = list(E[i]); ej = list(E[j])
    # only swap like with like (Lam with Lam, O with O) to keep the profile
    isO = lambda p: p >= n - (2*k - 1)
    if isO(ei[a]) != isO(ej[b]): continue
    ei[a], ej[b] = ej[b], ei[a]
    if len(set(ei)) < 3 or len(set(ej)) < 3: continue
    F = list(E); F[i] = tuple(sorted(ei)); F[j] = tuple(sorted(ej))
    # LL edges must join different loners
    okk = True
    for e in (F[i], F[j]):
        lam = [p for p in e if h <= p < n - (2*k - 1)]
        if len(lam) == 2 and (lam[0]-h)//3 == (lam[1]-h)//3: okk = False
    if not okk or not linear(F) or not pebble_circuit(n, list(F)) or has_f7_q8(n, list(F)): continue
    if val(F, X) != v0: continue
    c2 = bad_pairs(F, X, v0)
    if c2 <= cur or rng.random() < 0.002:
        E, cur = F, c2
        if step % 20000 == 0: print(step, cur, round(time.time()-t0), flush=True)
print('final bad (2,0) pairs', cur, 'steps', step)
if cur == 0:
    print('CIRCUIT', tuple(E))
    for (r_, a_) in ((2, 0), (1, 1), (2, 1), (2, 2)):
        print('LOC(%d,%d) improving move at X:' % (r_, a_), improving(n, E, X, r_, a_), flush=True)
    print('tau', tau(n, E, ub=4*k+2)[0], '4k', 4*k)
