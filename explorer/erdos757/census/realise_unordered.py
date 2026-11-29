"""Is an (unordered) 3-graph the exact progression hypergraph of some real (4,5)-set, in ANY order?
For every choice of a middle point per edge, take a generic point of the solution space of x_a + x_c = 2 x_b. The choice works
iff no further relation is forced: all coordinates distinct, every 3-term AP among the points is an edge with that middle, and
no x_a + x_d = x_b + x_c on four distinct points. (Order is then automatic: sort the generic point.) Exact rational arithmetic;
a coincidence counts only if it holds at two independent random points AND is in the row space (exact test).
Usage: python3 realise_unordered.py   (runs the H10 family and F7 minus a line, prints the verdicts)"""
import itertools, random, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction
from realise import nullspace, in_rowspace, rowvec

def generic(n, edges, rng):
    B = nullspace(n, edges)
    c = [rng.randrange(1, 10**15) for _ in B]
    return [sum(ci * b[i] for ci, b in zip(c, B)) for i in range(n)]

def try_middles(n, oriented):
    """oriented: list of (a, b, c) with b the middle. Returns an integer point set or None."""
    mids = [b for _, b, _ in oriented]
    if len(set(mids)) < len(mids): return None
    rng = random.Random(7); xs = [generic(n, oriented, rng) for _ in range(2)]
    E = {(min(a, c), b, max(a, c)) for a, b, c in oriented}
    def forced(plus, minus): return in_rowspace(n, oriented, rowvec(n, plus, minus))
    for x in xs:
        if len(set(x)) < n: return None
    for u, w in itertools.combinations(range(n), 2):
        for v in range(n):
            if v in (u, w): continue
            if all(x[u] + x[w] == 2 * x[v] for x in xs) and (u, v, w) not in E and forced((u, w), (v, v)): return None
    for a, b, c, d in itertools.combinations(range(n), 4):
        for (p, q), (r, s) in (((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c))):
            if all(x[p] + x[q] == x[r] + x[s] for x in xs) and forced((p, q), (r, s)): return None
    x = xs[0]; den = 1
    for v in x: den = den * v.denominator // __import__("math").gcd(den, v.denominator)
    X = [int(v * den) for v in x]; m0 = min(X)
    return [v - m0 for v in X]

def is45(A):
    return all(len({abs(p - q) for p, q in itertools.combinations(B, 2)}) >= 5 for B in itertools.combinations(A, 4))

def realisations(n, edges):
    out = []
    for choice in itertools.product(range(3), repeat=len(edges)):
        oriented = []
        for e, k in zip(edges, choice):
            e = sorted(e); b = e[k]; a, c = [v for v in e if v != b]; oriented.append((a, b, c))
        X = try_middles(n, oriented)
        if X is not None: out.append((oriented, X))
    return out

F7L = [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5), (2, 4, 6)]

def gadget(l, a, b):
    E = [F7L[i] for i in range(5) if i != l]
    L = F7L[l]
    E += [(7, 8, 9), tuple(sorted([8] + [v for v in L if v != b])), tuple(sorted([9] + [v for v in L if v != a]))]
    return E

if __name__ == "__main__":
    for l in range(5):
        E = [F7L[i] for i in range(5) if i != l]
        r = realisations(7, E)
        print("F7 minus line", l, "edges", E, "realisations", len(r), ("example " + str(sorted(r[0][1])) + " middles " + str(r[0][0])) if r else "")
    for l in range(5):
        for a in F7L[l]:
            for b in F7L[l]:
                if a == b: continue
                E = gadget(l, a, b); r = realisations(10, E)
                ex = ""
                if r:
                    X = r[0][1]; S = sorted(X)
                    aps = sum(1 for i, j, k in itertools.combinations(S, 3) if i + k == 2 * j)
                    ex = "example %s is45=%s APs=%d" % (S, is45(S), aps)
                print("H10 l=%d a=%d b=%d realisations %d %s" % (l, a, b, len(r), ex), flush=True)
