"""Lemma 5 of README.md on data: for every leaf u (edge uab) of every near-tight class, try the one-edge
reductions H - {u,a,b} + g and report why each candidate g is blocked (lin = linearity, sparse, F7, Q8) or the
slack of the reduced hypergraph (OK(s=...)).
Candidates: if a's other edge acd and b's other edge bef are disjoint, g in {cde, cdf, cef, def};
if they share one point ("shared"), g = the other three points {c, d, e, f}.
Lemma 5 says: if some candidate is OK and T holds below, the class has slack >= 2.
usage: python3 leaf_reduction.py
"""
import collections, gzip, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from aprime_core import H, has_q8, has_f7, alpha


def build(n, E):
    h = H(n)
    for e in E: h.add(tuple(sorted(e)))
    return h


def main():
    seen = set(); st = collections.Counter(); bad = 0
    path = os.path.join(HERE, "..", "tight", "results", "near_tight_classes.log.gz")
    for line in gzip.open(path, "rt"):
        if not line.startswith("CLASS"): continue
        head, rest = line.split(")", 1); n, m, t = map(int, head.split("(")[1].split(","))
        E = tuple(sorted(tuple(map(int, x.split("."))) for x in rest.split() if x.count(".") == 2 and x[0].isdigit()))
        if (n, E) in seen: continue
        seen.add((n, E))
        deg = collections.Counter(v for e in E for v in e)
        leaves = [v for v in range(n) if deg[v] == 1]
        if not leaves: continue
        q = "Q8" if has_q8(build(n, E)) else "Q8-free"; s = 3 * n + m - 9 * t
        for u in leaves:
            e = [e for e in E if u in e][0]; a, b = [x for x in e if x != u]
            if deg[a] != 2 or deg[b] != 2:
                st[(s, q, "deg(a),deg(b) = %d,%d" % tuple(sorted((deg[a], deg[b]))))] += 1; continue
            ea = [f for f in E if a in f and f != e][0]; eb = [f for f in E if b in f and f != e][0]
            c, d = [x for x in ea if x != a]; e1, f1 = [x for x in eb if x != b]
            keep = [v for v in range(n) if v not in (u, a, b)]; idx = {v: i for i, v in enumerate(keep)}
            E2 = [tuple(sorted(idx[x] for x in f)) for f in E if not ({u, a, b} & set(f))]
            if {c, d} & {e1, f1}:
                kind = "shared"; gs = [tuple({c, d, e1, f1})]
            else:
                kind = "disjoint"; gs = [(c, d, e1), (c, d, f1), (c, e1, f1), (d, e1, f1)]
            modes = []
            for g in gs:
                gg = tuple(sorted(idx[x] for x in g)); h = build(n - 3, E2)
                if not h.linear_ok(gg): modes.append("lin"); continue
                if not h.sparse_ok(gg): modes.append("sparse"); continue
                h.add(gg)
                if not h.q8_ok(gg): modes.append("Q8"); continue
                if has_f7(h): modes.append("F7"); continue
                tau2 = n - 3 - alpha(n - 3, h.edges); s2 = 3 * (n - 3) + len(h.edges) - 9 * tau2
                modes.append("OK(s=%d)" % s2)
                if s2 < 0: bad += 1
                if s < 2 and q == "Q8-free": bad += 1  # Lemma 5 would give slack >= 2
            st[(s, q, kind + " " + ",".join(sorted(modes)))] += 1
    for k, v in sorted(st.items()): print("slack %d %s, leaf %s: %d" % (k + (v,)))
    print("ALL CHECKS OK" if bad == 0 else "CHECK FAILED (%d)" % bad)


if __name__ == "__main__":
    main()
