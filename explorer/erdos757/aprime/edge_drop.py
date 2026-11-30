"""Check for README Lemma 14 (edge drop): two forced vertices in a common edge force slack >= 7.

For every connected Q8-free member M of C with at most NMAX points and every pair c, d of forced vertices lying in a
common edge g: tau(M - g) = tau(M), c and d are forced in M - g, s(M - g) = s(M) - 1, and M - g is in Q.
Prints the least s(M) over such pairs (Lemma 14 says >= 7), and the least s(M) over all members with >= 3 forced
vertices that are not pairwise non-adjacent.
usage: python3 edge_drop.py NMAX [classes.pkl]   (the optional pickle is a cached fv.enumerate_classes() list)
"""
import collections, itertools, os, pickle, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
NMAX = int(sys.argv[1]); PKL = sys.argv[2] if len(sys.argv) > 2 else None; sys.argv = [sys.argv[0], str(NMAX)]
import forced_vertices as fv
from aprime_core import H, alpha, has_q8, has_f7


def slack(n, E, a): return 3 * n + len(E) - 9 * (n - a)


def main():
    cl = pickle.load(open(PKL, 'rb')) if PKL else fv.enumerate_classes()
    cl = [(n, E) for n, E in cl if n <= NMAX]
    pairs = bad = 0; least = least3 = 99; by_n = collections.Counter()
    for n, E in cl:
        a = alpha(n, E); F = fv.forced(n, E, a)
        if len(F) < 2: continue
        s = slack(n, E, a); adj = False
        for c, d in itertools.combinations(F, 2):
            g = [e for e in E if c in e and d in e]
            if not g: continue
            adj = True; E2 = tuple(e for e in E if e != g[0]); a2 = alpha(n, E2)
            h = H(n)
            for e in E2: h.add(e)
            F2 = fv.forced(n, E2, a2)
            ok = a2 == a and c in F2 and d in F2 and slack(n, E2, a2) == s - 1 and not has_q8(h) and not has_f7(h)
            pairs += 1; by_n[n] += 1; least = min(least, s)
            if not ok: bad += 1; print("EDGE DROP FAILS", n, E, c, d)
        if adj and len(F) >= 3: least3 = min(least3, s)
    print("co-edged forced pairs by n:", sorted(by_n.items()))
    print(f"Lemma 14: {pairs} co-edged forced pairs, failures {bad}, least s(M) {least}")
    print(f"least s(M) with >= 3 forced vertices, some two co-edged: {least3}")
    print("ALL CHECKS OK" if bad == 0 else "CHECK FAILED")


if __name__ == "__main__":
    main()
