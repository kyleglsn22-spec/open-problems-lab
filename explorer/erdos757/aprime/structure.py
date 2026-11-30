"""Data checks behind README.md (Erdős #757, A').

1. Every near-tight class in ../tight/results/near_tight_classes.log.gz (A-slack 0, 1, 2; connected members of C):
   slack, Q8 or not, leaves (degree-1 vertices) or not, cut vertex or not; then the number of leaves by slack.  The Q8 test of aprime_core
   (twin centres) is cross-checked against a plain backtracking sub-hypergraph search on every class.
2. The six A-violators of C at (25, 23, 11) (../cell25/results/cell_25_23_11_D4.txt): leaves, and the A-slack of
   H - {u, a} for every leaf u and every neighbour a of u (Lemma 3 of README.md predicts 0), and whether that
   remainder contains Q8.
usage: python3 structure.py
"""
import collections, gzip, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from aprime_core import H, has_q8, has_f7, alpha

Q8 = [(0, 3, 5), (0, 4, 6), (1, 4, 5), (1, 6, 7), (2, 3, 6), (2, 5, 7)]


def contains(pattern, E):
    """Plain backtracking: is there an injective map of pattern vertices with every pattern edge an edge of E?"""
    Es = set(frozenset(e) for e in E)
    inc = collections.defaultdict(list)
    for e in E:
        for v in e: inc[v].append(e)
    order = pattern[:]

    def rec(i, mp, used):
        if i == len(order): return True
        pe = order[i]
        for e in E:
            for perm in ((0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)):
                img = [e[perm[k]] for k in range(3)]
                ok = True; new = {}
                for pv, hv in zip(pe, img):
                    if pv in mp:
                        if mp[pv] != hv: ok = False; break
                    elif pv in new:
                        if new[pv] != hv: ok = False; break
                    else:
                        if hv in used or hv in new.values(): ok = False; break
                        new[pv] = hv
                if not ok: continue
                mp2 = dict(mp); mp2.update(new)
                if rec(i + 1, mp2, used | set(new.values())): return True
        return False
    return rec(0, {}, set())


def build(n, E):
    h = H(n)
    for e in E: h.add(tuple(sorted(e)))
    return h


def cut_vertices(n, E):
    res = []
    for v in range(n):
        par = list(range(len(E)))
        def f(x):
            while par[x] != x: par[x] = par[par[x]]; x = par[x]
            return x
        byv = collections.defaultdict(list)
        for i, e in enumerate(E):
            for u in e:
                if u != v: byv[u].append(i)
        for l in byv.values():
            for i in l[1:]: par[f(i)] = f(l[0])
        if len({f(i) for i in range(len(E))}) > 1: res.append(v)
    return res


def part1():
    classes = {}
    path = os.path.join(HERE, "..", "tight", "results", "near_tight_classes.log.gz")
    for line in gzip.open(path, "rt"):
        if not line.startswith("CLASS"): continue
        head, rest = line.split(")", 1)
        n, m, t = map(int, head.split("(")[1].split(","))
        toks = rest.split()
        E = tuple(sorted(tuple(map(int, x.split("."))) for x in toks if x.count(".") == 2 and x[0].isdigit()))
        classes[(n, m, t, E)] = toks[1]
    stats = collections.Counter(); leafstats = collections.Counter(); mism = 0
    for (n, m, t, E), verdict in classes.items():
        q = has_q8(build(n, E))
        if q != contains(Q8, list(E)): mism += 1
        if has_f7(build(n, E)): mism += 1  # the engine already excludes F7; recheck
        deg = collections.Counter(v for e in E for v in e)
        leaf = any(deg[v] == 1 for v in range(n))
        cut = bool(cut_vertices(n, list(E)))
        stats[(3 * n + m - 9 * t, (n, m, t), "Q8" if q else "Q8-free", verdict,
               "has leaf" if leaf else "min degree 2", "cut vertex" if cut else "no cut vertex")] += 1
        leafstats[(3 * n + m - 9 * t, "Q8" if q else "Q8-free", sum(1 for v in range(n) if deg[v] == 1))] += 1
    print("PART 1: %d distinct classes; Q8 test mismatches against backtracking, plus classes with F7: %d" % (len(classes), mism))
    for k, v in sorted(stats.items()): print("  slack %d %s %s %s %s %s: %d" % (k + (v,)))
    print("PART 1b: number of leaves (degree-1 vertices) by slack")
    for k, v in sorted(leafstats.items()): print("  slack %d %s, %d leaves: %d classes" % (k + (v,)))
    return mism


def part2():
    print("PART 2: (25,23,11) violators of A in C")
    path = os.path.join(HERE, "..", "cell25", "results", "cell_25_23_11_D4.txt")
    bad = 0
    for line in open(path):
        if not line.startswith("C "): continue
        t = line.split(); n = int(t[1]); E = [tuple(map(int, x.split("."))) for x in t[3:]]
        deg = collections.Counter(v for e in E for v in e)
        leaves = [v for v in range(n) if deg[v] == 1]
        rows = []
        for u in leaves:
            e = [e for e in E if u in e][0]
            for a in e:
                if a == u: continue
                keep = [v for v in range(n) if v not in (u, a)]; idx = {v: i for i, v in enumerate(keep)}
                E2 = [tuple(idx[x] for x in f) for f in E if u not in f and a not in f]
                tau = n - 2 - alpha(n - 2, E2)
                s = 3 * (n - 2) + len(E2) - 9 * tau
                rows.append((u, a, deg[a], s, has_q8(build(n - 2, E2))))
                if s != 0: bad += 1
        print("  leaves %s; (leaf u, neighbour a, deg a, slack of H-{u,a}, H-{u,a} has Q8): %s" % (leaves, rows))
    return bad


if __name__ == "__main__":
    m1 = part1(); b2 = part2()
    print("ALL CHECKS OK" if m1 == 0 and b2 == 0 else "CHECK FAILED")
