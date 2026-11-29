"""Continue climbing from a 4-species search record of order k0: random moves along the order-k0 set
(some parameters pushed to random nearby targets with search4.grow), then try to reach order k0+1, k0+2, ...
Usage: python3 climb_from.py <log.jsonl> <seed> [--moves N] [--kmax 12] [--log out.jsonl]"""
import sys, json, random, argparse, os, math
import flint
from flint import arb
from search4 import Problem, climb, grow, free_entries, mid
ap = argparse.ArgumentParser()
ap.add_argument('log'); ap.add_argument('seed', type=int)
ap.add_argument('--moves', type=int, default=20); ap.add_argument('--kmax', type=int, default=12)
ap.add_argument('--prec', type=int, default=600); ap.add_argument('--spread', type=float, default=0.3)
ap.add_argument('--out', default=None)
a = ap.parse_args()
recs = [json.loads(l) for l in open(a.log) if l.strip()]
r = max([r for r in recs if r.get('theta')], key=lambda r: r['order'])
flint.ctx.prec = a.prec
s = r['pattern']; k0 = r['order']
P = Problem(s, a.prec)
theta0 = [arb(x) for x in r['theta']]
rng = random.Random(a.seed)
for mv in range(a.moves):
    n = len(theta0)
    idx = sorted(rng.sample(range(n), max(1, n - k0 - 1)))
    target = [theta0[c] + arb(rng.gauss(0, a.spread)) for c in idx]
    th, reached = grow(P, theta0, k0, idx, target)
    def logfn(k, t, Lk, final=False):
        rec = {'version': 'climb_from.py v1', 'from': os.path.basename(a.log), 'seed': a.seed, 'move': mv,
               'start': mv, 'order': k, 'pattern': s, 'theta': [x.mid().str(60, radius=False) for x in t],
               'Lk': Lk.str(10, radius=False), 'final': final, 'reached': reached}
        print(json.dumps(rec), flush=True)
        if a.out:
            open(a.out, 'a').write(json.dumps(rec) + '\n')
    best, k = climb(P, th, k0, a.kmax, 6, log=lambda k, t, Lk: logfn(k, t, Lk))
    if best:
        logfn(best[0], best[1], best[2], final=True)
