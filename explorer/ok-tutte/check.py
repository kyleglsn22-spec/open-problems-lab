"""Brute-force cross-check for OK-1 (Ok's Conjecture 7.2.1), independent of the Lean code.
G: vertices u=0, v=1, w=2; edge e=uv, 4 parallel uw edges, 5 parallel vw edges."""
import itertools
from fractions import Fraction
E = [(0, 1)] + [(0, 2)] * 4 + [(1, 2)] * 5
n = 3
def acyclic(edges, o):
    arcs = [(a, b) if d else (b, a) for (a, b), d in zip(edges, o)]
    return any(all(r[a] < r[b] for a, b in arcs) for r in itertools.permutations(range(n)))
def a(edges): return sum(acyclic(edges, o) for o in itertools.product((0, 1), repeat=len(edges)))
def connected(edges):
    seen = {0}; ch = True
    while ch:
        ch = False
        for x, y in edges:
            if (x in seen) != (y in seen): seen |= {x, y}; ch = True
    return len(seen) == n
def tau(edges): return sum(connected(S) for S in itertools.combinations(edges, n - 1))
aG, tG, aH, tH = a(E), tau(E), a(E[1:]), tau(E[1:])
print("a(G)=%d tau(G)=%d a(G-e)=%d tau(G-e)=%d" % (aG, tG, aH, tH))
print("rho(G)=%s rho(G-e)=%s  conjecture fails: %s" % (Fraction(aG, tG), Fraction(aH, tH), aG * tH > aH * tG))
assert (aG, tG, aH, tH) == (6, 29, 4, 20) and connected(E) and connected(E[1:])
