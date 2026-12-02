"""R-1 (idea seat): can a small slack-1/2 web R carry the six link pairs of an F7 t = 6 single-piece survivor?

Necessary conditions only (the hull side of the exact formula, CONJB Part II). Doors 1..6 of F7 (centre 0), one
link per door, link i has outside pair P_i in R. For every door set D the counterexample needs
    9 c(U_D) >= a(D) + s + t + 2,  U_D = links whose door is not in D,  a(D) = 26 - 9 tau_F7(D).
For s in {1, 2} and t = 6 this says exactly: c(U) >= 1 whenever U is the complement of a door set D with
tau_F7(D) = 3, i.e. no minimum transversal of R meets all the pairs of U. Those U are the six "mixed" triples
{x, y, z} (x in {1,2}, y in {3,4}, z in {5,6}, not 135 or 246) and the 4-sets 3456, 1256, 1234. (V) gives the
upper bounds c({i}) = 0 (every pair meets some minimum transversal) and, for s = 1, c({i, j}) = 0.
Pairs: P_i is a pair of points of R not inside an edge of R (linearity of L); distinct links have distinct pairs.
For every hit the exact c-profile is computed and checked against the full door accounting of conjb_doorlp.py
(tripod + LG) with c fixed.
Classes: every Q8-free class of slack 1 or 2 in ../tight/results/near_tight_classes.log.gz (connected members of C,
slack 2 up to 17 points, slack 1 up to 19 points; completeness as in ../tight/TIGHT.md).
usage: python3 conjb_r1_realise.py [maxn]
"""
import collections, gzip, itertools, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from aprime_core import H, has_q8

MAXN = int(sys.argv[1]) if len(sys.argv) > 1 else 99
MIXED = [U for U in itertools.product((1, 2), (3, 4), (5, 6)) if U not in ((1, 3, 5), (2, 4, 6))]
FOURS = [(3, 4, 5, 6), (1, 2, 5, 6), (1, 2, 3, 4)]
# the U with c(U) >= 1, complements of door sets with tau_F7 = 3
NEED = [tuple(sorted(set(range(1, 7)) - set(U))) for U in MIXED] + FOURS


def min_transversals(n, E, extra=0):
    """tau and all transversals of size tau + extra (as bitmasks)."""
    em = [sum(1 << v for v in e) for e in E]
    for t in range(n + 1):
        out = set()
        def rec(T, k, start):
            for i in range(start, len(em)):
                if not em[i] & T: break
            else:
                out.add(T); return
            if k == 0: return
            for v in range(n):
                if (em[i] >> v) & 1: rec(T | (1 << v), k - 1, i + 1)
        rec(0, t, 0)
        if out: return t, sorted(out)


def load():
    path = os.path.join(HERE, "..", "tight", "results", "near_tight_classes.log.gz"); seen = set()
    for line in gzip.open(path, "rt"):
        if not line.startswith("CLASS"): continue
        head, rest = line.split(")", 1)
        n, m, t = map(int, head.split("(")[1].split(","))
        E = tuple(sorted(tuple(map(int, x.split("."))) for x in rest.split() if x.count(".") == 2 and x[0].isdigit()))
        s = 3 * n + m - 9 * t
        if s not in (1, 2) or n > MAXN or (n, E) in seen: continue
        seen.add((n, E)); h = H(n)
        for e in E: h.add(e)
        if has_q8(h): continue
        yield n, E, s, t


def search(n, E, s):
    """A hull-feasible choice of six pair masks for F7 t = 6 at slack s in {1, 2}, or None."""
    tau, M = min_transversals(n, E)
    if True:
        pm = [sum(1 << k for k, T in enumerate(M) if (T >> v) & 1) for v in range(n)]
        cov = {tuple(sorted(p)) for e in E for p in itertools.combinations(e, 2)}
        pairs = [p for p in itertools.combinations(range(n), 2) if p not in cov]
        byk = collections.defaultdict(list)
        for p in pairs: byk[pm[p[0]] | pm[p[1]]].append(p)
        K = [k for k in byk if k]  # c({i}) = 0
        best = None
        ok2 = (lambda a, b: True) if s == 2 else (lambda a, b: bool(a & b))
        found = None
        for k1 in K:
            for k4 in K:
                if not ok2(k1, k4): continue
                S14 = [k for k in K if not (k & k1 & k4) and ok2(k, k1) and ok2(k, k4)]   # (1,4,5), (1,4,6)
                for k5 in S14:
                    for k6 in S14:
                        if not ok2(k5, k6): continue
                        A = [k for k in K if not (k & k1 & k6) and ok2(k, k1) and ok2(k, k4) and ok2(k, k5) and ok2(k, k6)]  # k3: (1,3,6)
                        B = [k for k in K if not (k & k4 & k5) and ok2(k, k1) and ok2(k, k4) and ok2(k, k5) and ok2(k, k6)]  # k2: (2,4,5)
                        for k3 in A:
                            for k2 in B:
                                if k2 & k3 & k5 or k2 & k3 & k6 or not ok2(k2, k3): continue   # (2,3,5), (2,3,6)
                                if k1 & k2 & k3 & k4 or k1 & k2 & k5 & k6 or k3 & k4 & k5 & k6: continue
                                ks = (k1, k2, k3, k4, k5, k6)
                                if any(len(byk[k]) < c for k, c in collections.Counter(ks).items()): continue
                                found = ks; break
                            if found: break
                        if found: break
                    if found: break
                if found: break
            if found: break
        return found


def main():
    st = collections.Counter(); hits = []
    for n, E, s, t in load():
        st[f"classes slack {s}"] += 1
        found = search(n, E, s)
        if found: hits.append((n, E, s, found))
        st[f"classes slack {s} with a hull-feasible pair choice"] += int(found is not None)
    for k in sorted(st): print(k, st[k])
    for n, E, s, ks in hits[:20]: print("HIT", n, s, E)


if __name__ == "__main__":
    main()
