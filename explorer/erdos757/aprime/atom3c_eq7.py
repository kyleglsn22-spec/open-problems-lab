"""Slack-7 connected members of Q with >= 3 forced points (757-63, data for ATOM3C.md §5).

usage: python3 atom3c_eq7.py NMAX          enumerate all connected members of Q up to NMAX points (forced_vertices.py)
       python3 atom3c_eq7.py --log FILE    re-check the EQ lines of an earlier run
For each class L with s(L) = 7 and k >= 3 forced points, and each forced triple abc, it prints
  adj      two of a, b, c share an edge of L;
  blocked  adj, or L + abc is not in Q (Conjecture B's hypothesis; Lemma E4's "moreover");
  gadget   L + the 7-point triangle gadget of ATOM3.md §8 (x1x2a, x1x3b, x2x3c, k_i y x_i, k1k2k3) is in Q
           for some assignment of a, b, c;
and C3: every two forced points p, q lie in a transversal of L with tau(L) + 1 points (Lemma C3's conclusion).
It also checks the 27-point f3_hunt witness (results/f3_hunt_seed13_witness.log).
"""
import ast, collections, itertools, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from aprime_core import H, has_f7, alpha

W27 = [(0, 1, 3), (0, 2, 22), (0, 25, 26), (1, 22, 25), (2, 3, 23), (2, 24, 25), (3, 4, 7), (4, 5, 8), (4, 6, 18),
       (4, 21, 23), (5, 7, 20), (5, 18, 21), (6, 8, 19), (6, 20, 21), (8, 9, 12), (9, 10, 13), (9, 11, 14), (9, 17, 19),
       (10, 12, 16), (10, 14, 17), (11, 13, 15), (11, 16, 17), (14, 15, 16), (18, 19, 20), (22, 23, 24)]


def inQ(n, E):
    h = H(n)
    for e in E:
        e = tuple(sorted(e))
        if not (h.linear_ok(e) and h.sparse_ok(e)): return False
        h.add(e)
        if not h.q8_ok(e): return False
    return not has_f7(h)


def tau(n, E): return n - alpha(n, E)


def delete(n, E, D):
    keep = [v for v in range(n) if v not in D]; idx = {v: i for i, v in enumerate(keep)}
    return len(keep), [tuple(idx[v] for v in e) for e in E if not set(e) & set(D)]


def forced(n, E):
    t = tau(n, E); return [v for v in range(n) if tau(*delete(n, E, (v,))) == t]


def check(n, E, F):
    t = tau(n, E); s = 3 * n + len(E) - 9 * t; assert s == 7 and inQ(n, E) and sorted(F) == forced(n, E)
    rows = []
    for a, b, c in itertools.combinations(F, 3):
        adj = any(len(set(e) & {a, b, c}) >= 2 for e in E)
        blocked = adj or not inQ(n, list(E) + [(a, b, c)])
        x1, x2, x3, y, k1, k2, k3 = range(n, n + 7)
        gad = any(inQ(n + 7, list(E) + [(x1, x2, A), (x1, x3, B), (x2, x3, C), (k1, y, x1), (k2, y, x2), (k3, y, x3),
                                         (k1, k2, k3)]) for A, B, C in itertools.permutations((a, b, c)))
        rows.append(((a, b, c), adj, blocked, gad))
    c3 = all(tau(*delete(n, E, (p, q))) <= t - 1 for p, q in itertools.combinations(F, 2))
    return rows, c3


def from_log(path):
    for line in open(path):
        if line.startswith("EQ"):
            p = line.split(None, 5); rest = p[5]; i = rest.index(")) [")
            yield int(p[1]), ast.literal_eval(rest[:i + 2]), ast.literal_eval(rest[i + 3:])


def enumerate_eq(nmax):
    sys.argv = [sys.argv[0], str(nmax)]
    import forced_vertices as fv
    for n, E in fv.enumerate_classes():
        a = alpha(n, E); s = 3 * n + len(E) - 9 * (n - a)
        if s != 7: continue
        F = fv.forced(n, E, a)
        if len(F) >= 3: yield n, E, F


def main():
    src = from_log(sys.argv[2]) if sys.argv[1] == "--log" else enumerate_eq(int(sys.argv[1]))
    by_n = collections.Counter(); allok = True
    for n, E, F in list(src) + [(27, W27, forced(27, W27))]:
        rows, c3 = check(n, E, F); by_n[n] += 1
        print("EQ", n, len(E), 7, len(F), tuple(E), F)
        print("   triples (abc, adj, blocked, gadget in Q):", rows, " C3:", c3)
    print("slack-7, k>=3 classes by n (27 = the f3_hunt witness):", sorted(by_n.items()))


if __name__ == "__main__":
    main()
