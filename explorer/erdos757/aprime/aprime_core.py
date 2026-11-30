"""Shared helpers for the A' notes (Erdős #757): hypergraph with class tests, Q8 test, independence number.

Class C = linear 3-graphs with e[S] <= |S| - 2 for every vertex set S with |S| >= 2, and "F7-free" in the sense of
Lab/HenningYeo/Basic.lean: no copy of the 5-edge configuration {012, 034, 056, 135, 246} (Fano plane minus two
lines). Sparsity does NOT imply this (5 edges on 7 points). Q8 test: two vertices x, y whose links contain
perfect matchings of the same 6-vertex set (that is exactly a copy of Q8, see README.md).
"""
from itertools import combinations
from pysat.solvers import Minisat22
from pysat.card import CardEnc, EncType


class H:
    def __init__(self, n):
        self.n = n
        self.edges = []          # list of sorted tuples
        self.pairs = set()       # covered pairs
        self.inc = [set() for _ in range(n)]  # vertex -> set of edge tuples

    def copy(self):
        h = H(self.n); h.edges = self.edges[:]; h.pairs = set(self.pairs)
        h.inc = [set(s) for s in self.inc]; return h

    def add(self, f):
        self.edges.append(f)
        for a, b in combinations(f, 2): self.pairs.add((a, b))
        for v in f: self.inc[v].add(f)

    def remove(self, f):
        self.edges.remove(f)
        for a, b in combinations(f, 2): self.pairs.discard((a, b))
        for v in f: self.inc[v].discard(f)

    # --- class tests for adding f ---
    def linear_ok(self, f):
        return all(p not in self.pairs for p in combinations(f, 2))

    def sparse_ok(self, f):
        """Given self sparse, is self + f sparse?  Hall test: f demands 3 vertices, every other edge 1."""
        demands = [f, f, f] + self.edges
        match_v = {}
        def aug(i, seen):
            for v in demands[i]:
                if v in seen: continue
                seen.add(v)
                if v not in match_v or aug(match_v[v], seen):
                    match_v[v] = i; return True
            return False
        for i in range(len(demands)):
            if not aug(i, set()): return False
        return True

    def link(self, x):
        return [tuple(v for v in e if v != x) for e in self.inc[x]]

    def q8_ok(self, f):
        """No Q8 copy uses f (call with f already added). Every copy of Q8 through f has one of the
        vertices of f as a centre x, with f among the 3 edges of x; the loop tries every such x."""
        for x in f:
            p = tuple(v for v in f if v != x)
            others = [q for q in self.link(x) if q != p]
            for q, r in combinations(others, 2):
                W = set(p) | set(q) | set(r)
                if len(W) != 6: continue
                for y in range(self.n):
                    if y == x or y in W or len(self.inc[y]) < 3: continue
                    cov = set()
                    for s in self.link(y):
                        if set(s) <= W: cov |= set(s)
                    if cov == W: return False
        return True


def has_f7(h):
    """Copy of {012, 034, 056, 135, 246}: a centre x with three link pairs partitioning a 6-set W, and an edge e1
    inside W with one point from each pair whose complement W - e1 is also an edge."""
    E = set(h.edges)
    for x in range(h.n):
        L = h.link(x)
        for p, q, r in combinations(L, 3):
            W = set(p) | set(q) | set(r)
            if len(W) != 6: continue
            for i in p:
                for j in q:
                    for k in r:
                        e1 = tuple(sorted((i, j, k)))
                        e2 = tuple(sorted(W - set(e1)))
                        if e1 in E and e2 in E: return True
    return False


def has_q8(h):
    for x in range(h.n):
        L = h.link(x)
        if len(L) < 3: continue
        for p, q, r in combinations(L, 3):
            W = set(p) | set(q) | set(r)
            if len(W) != 6: continue
            for y in range(h.n):
                if y == x or y in W: continue
                cov = set()
                for s in h.link(y):
                    if set(s) <= W: cov |= set(s)
                if cov == W: return True
    return False


def indep_at_least(n, edges, k):
    """Is there an independent set (no edge inside) of size >= k?"""
    if k <= 0: return True
    if k > n: return False
    s = Minisat22()
    for e in edges: s.add_clause([-(v + 1) for v in e])
    card = CardEnc.atleast(lits=list(range(1, n + 1)), bound=k, top_id=n, encoding=EncType.seqcounter)
    for c in card.clauses: s.add_clause(c)
    r = s.solve(); s.delete(); return r


def alpha(n, edges):
    k = n
    while not indep_at_least(n, edges, k): k -= 1
    return k




def slack(h, a):
    """A-slack 3n + m - 9 tau, given the independence number a."""
    return 3 * h.n + len(h.edges) - 9 * (h.n - a)
