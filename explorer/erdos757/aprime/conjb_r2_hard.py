"""R-2 (idea seat): how many "hard" triples can six link pairs form in a small slack-2 web?

Data only. For a class R, a pair is two points of R not inside an R-edge with c({pair}) = 0 (it meets some minimum
transversal). A triple of distinct pairs is hard when no minimum transversal of R meets all three (c = 1). For each
Q8-free class of slack s in the near-tight list (connected), report:
  - the largest number of hard triples among any six distinct pairs (pattern-free), and
  - whether two hard triples among six pairs can share two pairs.
The F7 t = 6 survivor needs six hard triples on six pairs with the pattern {1,2} x {3,4} x {5,6} minus 135, 246
(DOORS.md section 10), in which hard triples share two pairs (145 and 146).
usage: python3 conjb_r2_hard.py [slack] [maxn]
"""
import collections, itertools, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
SL = int(sys.argv[1]) if len(sys.argv) > 1 else 2
MAXN = int(sys.argv[2]) if len(sys.argv) > 2 else 99
sys.argv = sys.argv[:1] + [str(MAXN)]
import conjb_r1_realise as R


def stats(n, E):
    tau, M = R.min_transversals(n, E)
    pm = [sum(1 << k for k, T in enumerate(M) if (T >> v) & 1) for v in range(n)]
    cov = {tuple(sorted(p)) for e in E for p in itertools.combinations(e, 2)}
    mult = collections.Counter(pm[a] | pm[b] for a, b in itertools.combinations(range(n), 2) if (a, b) not in cov)
    mult.pop(0, None)
    K = sorted(mult)
    hard = []
    for x in itertools.combinations_with_replacement(K, 3):
        if x[0] & x[1] & x[2]: continue
        c = collections.Counter(x)
        if all(mult[k] >= v for k, v in c.items()): hard.append(x)
    best = 0; share2 = False
    # DFS over sets of hard triples whose union (as a multiset of masks, max multiplicity per triple) has <= 6 pairs
    def need(sel):
        c = collections.Counter()
        for x in sel:
            for k, v in collections.Counter(x).items(): c[k] = max(c[k], v)
        return c
    def dfs(i, sel):
        nonlocal best, share2
        best = max(best, len(sel))
        for j in range(i, len(hard)):
            c = need(sel + [hard[j]])
            if sum(c.values()) > 6 or any(mult[k] < v for k, v in c.items()): continue
            if any(sum((collections.Counter(hard[j]) & collections.Counter(y)).values()) >= 2 for y in sel): share2 = True
            dfs(j + 1, sel + [hard[j]])
    dfs(0, [])
    return best, share2, len(hard)


def main():
    st = collections.Counter()
    for n, E, s, t in R.load():
        if s != SL: continue
        best, share2, nh = stats(n, E)
        st[(n, f"max hard triples on 6 pairs = {best}", "two sharing two pairs" if share2 else "never two sharing two")] += 1
    for k in sorted(st): print(k, st[k])


if __name__ == "__main__":
    main()
