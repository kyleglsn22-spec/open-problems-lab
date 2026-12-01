"""F3 counterexample hunt (Erdős #757, after notes 757-26).  F3: a connected member of Q with slack exactly 6 has at
most two forced points.  By F+ (README), a connected member with k forced points should have slack >= 1 + min(2k, 6).
Score(M) = s(M) + 3 * max(0, 3 - k).  If F+ holds, score >= 7 for every connected M in Q; a connected M in Q with
k >= 3 and s <= 6 (score <= 6) would refute F3 (Theorem 10 forces s = 6 then).
Simulated annealing on connected members of Q with at most NMAX points.  Moves: pendant edge on a new point; new
point with two edges; new edge among old points; delete an edge (stay connected); delete a point of degree <= 2.
Class tests are incremental (aprime_core.H: linearity, Hall-type sparsity test, Q8 through the new edge) plus a
full F7 test.  tau and forced points by SAT.
usage: python3 f3_hunt.py SEED STEPS NMAX CLASSES_PKL   (prints a full summary every 20,000 steps)"""
import collections, itertools, math, pickle, random, sys, os, time
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from aprime_core import H, has_f7, has_q8, alpha
from joba_cuts import edge_components, all_classes


def build(n, E):
    """return H object if (n, E) is in Q, else None (edges added one at a time with incremental tests)."""
    h = H(n)
    for e in E:
        e = tuple(sorted(e))
        if not h.linear_ok(e) or not h.sparse_ok(e): return None
        h.add(e)
        if not h.q8_ok(e): return None
    if has_f7(h): return None
    return h


def connected(n, E):
    cs = edge_components(n, E)
    return len(cs) == 1 and len(cs[0]) == n


def evaluate(n, E):
    a = alpha(n, E); t = n - a; s = 3 * n + len(E) - 9 * t
    k = sum(1 for v in range(n) if (n - alpha(n, E + [(v,)])) > t)
    return s, k, s + 3 * max(0, 3 - k)


def relabel(n, E, drop):
    keep = [v for v in range(n) if v not in drop]; idx = {v: i for i, v in enumerate(keep)}
    return len(keep), [tuple(sorted(idx[v] for v in e)) for e in E if not set(e) & set(drop)]


def propose(n, E, NMAX, rng):
    co = {frozenset(p) for e in E for p in itertools.combinations(e, 2)}
    r = rng.random()
    if r < 0.25 and n < NMAX:
        u, w = rng.sample(range(n), 2)
        if frozenset((u, w)) in co: return None
        return n + 1, E + [(u, w, n)]
    if r < 0.45 and n < NMAX:
        pts = rng.sample(range(n), 4)
        if frozenset(pts[:2]) in co or frozenset(pts[2:]) in co: return None
        return n + 1, E + [(pts[0], pts[1], n), (pts[2], pts[3], n)]
    if r < 0.7:
        g = tuple(sorted(rng.sample(range(n), 3)))
        if any(frozenset(p) in co for p in itertools.combinations(g, 2)): return None
        return n, E + [g]
    if r < 0.9 and len(E) > 1:
        g = rng.choice(E); E2 = [e for e in E if e != g]
        return n, E2
    d = collections.Counter(v for e in E for v in e)
    small = [v for v in range(n) if d[v] <= 2]
    if not small or n <= 4: return None
    return relabel(n, E, [rng.choice(small)])


def reader(K):
    O = [0, 49, 75, 83, 98, 101, 117, 119, 121, 159, 269]
    pts = set(Fr(x) for x in O); cur = [Fr(x) for x in O]
    for _ in range(K):
        cur = [101 + Fr(18, 269) * x for x in cur]; pts |= set(cur)
    A = sorted(pts); idx = {a: i for i, a in enumerate(A)}
    return len(A), [tuple(sorted((i, idx[(A[i] + A[k]) / 2], k))) for i, k in itertools.combinations(range(len(A)), 2) if (A[i] + A[k]) / 2 in idx]


def main():
    seed, STEPS, NMAX = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); rng = random.Random(seed)
    seeds = [reader(K) for K in range(3)] + [(7, [(0, 1, 2), (0, 3, 4), (1, 4, 5), (3, 5, 6)])]
    seeds += [(n, list(E)) for n, E, s, q8 in all_classes() if s == 0 and n == 14 and not q8]
    six = []
    for n, E in pickle.load(open(sys.argv[4], 'rb')):
        if n >= 9:
            a = alpha(n, list(E))
            if 3 * n + len(E) - 9 * (n - a) in (6, 7): six.append((n, list(E)))
    rng.shuffle(six); seeds += six[:40]
    best = {}; hits = []; stats = collections.Counter(); t0 = time.time()
    n, E = seeds[rng.randrange(len(seeds))]; cur = evaluate(n, E)[2]; T = 2.0
    for step in range(STEPS):
        if step % 400 == 0 and step:
            n, E = seeds[rng.randrange(len(seeds))]; cur = evaluate(n, E)[2]   # restart
        if step % 20000 == 0 and step: report(seed, step, t0, stats, best, hits)
        p = propose(n, E, NMAX, rng)
        if p is None: stats['bad proposal'] += 1; continue
        n2, E2 = p
        if not connected(n2, E2): stats['disconnected'] += 1; continue
        if build(n2, E2) is None: stats['not in Q'] += 1; continue
        s, k, sc = evaluate(n2, E2); stats['evaluated'] += 1
        key = (n2, min(k, 3))
        if key not in best or s < best[key][0]: best[key] = (s, k, sorted(E2))
        if k >= 3 and s <= 6:
            hits.append((n2, s, k, sorted(E2))); print("HIT", n2, s, k, sorted(E2), flush=True)
        if sc <= cur or rng.random() < math.exp((cur - sc) / T):
            n, E, cur = n2, E2, sc
    report(seed, step + 1, t0, stats, best, hits)


def report(seed, steps, t0, stats, best, hits):
    print(f"seed {seed}: {steps} steps, {time.time()-t0:.0f}s, stats {dict(stats)}")
    print("least slack per (n, min(k,3)) -> (s, k):")
    for kk in sorted(best): print("   ", kk, best[kk][:2])
    print("F+ check: any (n, k>=3) with s < 7?", [kk for kk in best if kk[1] >= 3 and best[kk][0] < 7])
    for kk in sorted(best):
        if kk[1] >= 3 and best[kk][0] <= 7: print("    witness", kk, best[kk])
    print("hits:", len(hits), flush=True)


if __name__ == '__main__':
    main()
