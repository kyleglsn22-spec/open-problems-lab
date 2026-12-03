"""Checks for README Lemma 9 (pendant lemma) and the leaf pair property (Conjecture LP).

1. Lemma 9 identity: for every connected Q8-free member M of C with at most NMAX points and every pair c, d of forced
   vertices not in a common edge, M + cdz (z a new point) is in Q and s(M + cdz) = s(M) - 5. Also prints the least
   s(M) over such pairs (Lemma 9 says >= 6).
2. Leaf pair property: in every slack-1 Q8-free class with a leaf b (edge bef), every vertex outside {b, e, f} lies in a
   minimum transversal together with b. Tested on the same enumeration and on the near-tight log (slack-1 classes).
usage: python3 pendant_leafpair.py NMAX   (NMAX = 11: about 2 minutes)
"""
import collections, gzip, itertools, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
NMAX = int(sys.argv[1]); sys.argv = [sys.argv[0], str(NMAX)]
import forced_vertices as fv
from aprime_core import H, alpha, indep_at_least, has_q8, has_f7


def avoid_ok(n, E, a, S):
    """Is there an independent set of size a avoiding S (i.e. a minimum transversal containing S)?"""
    keep = [x for x in range(n) if x not in S]; idx = {x: i for i, x in enumerate(keep)}
    return indep_at_least(len(keep), [tuple(idx[x] for x in f) for f in E if not set(f) & set(S)], a)


def slack(n, E, a): return 3 * n + len(E) - 9 * (n - a)


def leaf_pair_fails(n, E, a):
    deg = collections.Counter(v for e in E for v in e); out = []
    for b in [v for v in range(n) if deg[v] == 1]:
        e = [f for f in E if b in f][0]
        bad = [x for x in range(n) if x not in e and not avoid_ok(n, E, a, {b, x})]
        out.append((b, bad))
    return out


def near_tight_slack1():
    seen = set()
    path = os.path.join(HERE, '..', 'tight', 'results', 'near_tight_classes.log.gz')
    for line in gzip.open(path, 'rt'):
        if not line.startswith('CLASS'): continue
        head, rest = line.split(')', 1); n, m, t = map(int, head.split('(')[1].split(','))
        E = tuple(sorted(tuple(map(int, x.split('.'))) for x in rest.split() if x.count('.') == 2 and x[0].isdigit()))
        if (n, E) in seen or 3 * n + m - 9 * t != 1: continue
        seen.add((n, E)); h = H(n)
        for e in E: h.add(e)
        if not has_q8(h): yield n, E


def main():
    cl = fv.enumerate_classes()
    print("connected Q classes by n:", sorted(collections.Counter(n for n, E in cl).items()))
    pairs = bad = 0; least = 99; lp_tot = lp_bad = 0
    for n, E in cl:
        a = alpha(n, E); s = slack(n, E, a); F = fv.forced(n, E, a)
        for c, d in itertools.combinations(F, 2):
            if any(c in e and d in e for e in E): continue
            E2 = E + ((c, d, n),); h = H(n + 1)
            for e in E2: h.add(e)
            ok = not has_q8(h) and not has_f7(h) and slack(n + 1, E2, alpha(n + 1, E2)) == s - 5
            pairs += 1; least = min(least, s)
            if not ok: bad += 1; print("LEMMA 9 IDENTITY FAILS", n, E, c, d)
        if s == 1:
            for b, xs in leaf_pair_fails(n, E, a):
                lp_tot += 1
                if xs: lp_bad += 1; print("LEAF PAIR FAILS", n, E, b, xs)
    print(f"Lemma 9: {pairs} non-co-edged forced pairs, identity failures {bad}, least s(M) {least}")
    print(f"leaf pair property, enumeration: {lp_tot} leaves, failures {lp_bad}")
    nt_tot = nt_bad = 0
    for n, E in near_tight_slack1():
        for b, xs in leaf_pair_fails(n, E, alpha(n, E)):
            nt_tot += 1
            if xs: nt_bad += 1; print("LEAF PAIR FAILS (near-tight)", n, E, b, xs)
    print(f"leaf pair property, near-tight slack-1 Q8-free classes: {nt_tot} leaves, failures {nt_bad}")
    print("ALL CHECKS OK" if bad == 0 and lp_bad == 0 and nt_bad == 0 else "CHECK FAILED")


if __name__ == "__main__":
    main()
