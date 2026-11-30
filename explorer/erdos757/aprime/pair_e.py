"""Conjecture PAIR-E (README): in a slack-1 member of Q, two points that share no edge lie together in some minimum
transversal. Counts, for every slack-1 Q8-free class in the near-tight log (and, with NMAX given, every connected
slack-1 class from the enumeration of forced_vertices.py), the pairs of points that lie in no common minimum
transversal ("non-co-optimal"), and how many of them lie inside an edge.
usage: python3 pair_e.py [NMAX]   (near-tight part: about 15 minutes)
"""
import collections, os, sys
from itertools import combinations
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 0
sys.argv = [sys.argv[0], str(NMAX)]
from aprime_core import alpha
from pendant_leafpair import avoid_ok, near_tight_slack1, slack


def tally(classes, st):
    bad = 0
    for n, E in classes:
        a = alpha(n, E)
        if slack(n, E, a) != 1: continue
        deg = collections.Counter(v for e in E for v in e)
        inside = {frozenset(p) for e in E for p in combinations(e, 2)}
        nc = [p for p in combinations(range(n), 2) if not avoid_ok(n, E, a, set(p))]
        off = [p for p in nc if frozenset(p) not in inside]
        if off: bad += 1; print("PAIR-E FAILS", n, E, off)
        st[(n, any(deg[v] == 1 for v in range(n)), len(nc), len(nc) - len(off))] += 1
    return bad


def show(st):
    for (n, leaf, k, kin), c in sorted(st.items()):
        print(f"  {c} classes: n={n} leaf={leaf} non-co-optimal pairs={k} (inside an edge: {kin})")


def main():
    bad = 0
    if NMAX:
        import forced_vertices as fv
        st = collections.Counter(); bad += tally(fv.enumerate_classes(), st)
        print(f"connected slack-1 classes up to {NMAX} points:"); show(st)
    st = collections.Counter(); bad += tally(near_tight_slack1(), st)
    print("near-tight slack-1 Q8-free classes:"); show(st)
    print("ALL CHECKS OK" if bad == 0 else "CHECK FAILED")


if __name__ == "__main__":
    main()
