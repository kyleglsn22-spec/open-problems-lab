"""On-call 19 request 2: PAIR-E beyond slack 1.

For every connected Q8-free member M of C with at most NMAX points and slack 2..5: list the pairs u, v that share no
edge and lie in no common minimum transversal (no maximum independent set misses both). Report, per slack, the number
of classes, the number of such pairs, and the (deg u, deg v) patterns, plus whether either point is forced.
usage: python3 pair_e_slack.py NMAX [classes.pkl]
"""
import collections, itertools, os, pickle, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
NMAX = int(sys.argv[1]); PKL = sys.argv[2] if len(sys.argv) > 2 else None; sys.argv = [sys.argv[0], str(NMAX)]
import forced_vertices as fv
from aprime_core import alpha
from conjb_ext20_core import max_indep_sets


def main():
    cl = pickle.load(open(PKL, 'rb')) if PKL else fv.enumerate_classes()
    ncl = collections.Counter(); npairs = collections.Counter(); pat = collections.defaultdict(collections.Counter)
    least_sum = {}; ex = {}
    for n, E in cl:
        if n > NMAX: continue
        a = alpha(n, E); s = 3 * n + len(E) - 9 * (n - a)
        if not 2 <= s <= 5: continue
        ncl[s] += 1
        I = max_indep_sets(n, E, a); comp = [frozenset(range(n)) - S for S in I]  # minimum transversals
        deg = collections.Counter(v for e in E for v in e)
        forced = {v for v in range(n) if not any(v in T for T in comp)}
        adj = {frozenset(p) for e in E for p in itertools.combinations(e, 2)}
        for u, v in itertools.combinations(range(n), 2):
            if frozenset((u, v)) in adj or any(u in T and v in T for T in comp): continue
            npairs[s] += 1; d = tuple(sorted((deg[u], deg[v])))
            pat[s][(d, (u in forced) + (v in forced))] += 1
            if sum(d) < least_sum.get(s, 99): least_sum[s] = sum(d); ex[s] = (n, E, u, v)
    for s in sorted(ncl):
        print(f"slack {s}: {ncl[s]} classes, {npairs[s]} non-adjacent non-co-optimal pairs, least degree sum {least_sum.get(s)}")
        print("   ((deg u, deg v), #forced among u,v): count ->", sorted(pat[s].items()))
        if s in ex: print("   example with least degree sum:", ex[s])


if __name__ == "__main__":
    main()
