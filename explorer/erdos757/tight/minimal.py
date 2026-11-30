"""Check a list of forbidden configurations: certificate (cert.py), edge-minimality, pairwise non-isomorphism.
For each configuration and each single edge deleted, report whether the rest is REALISABLE (exact progression hypergraph
of a real (4,5)-set, induced; an integer witness set is given) or only monotonically realisable.
Usage: python3 minimal.py LISTFILE > OUT   (LISTFILE lines: NAME a.b.c a.b.c ...)"""
import sys, os, json, itertools
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from tight import realisable, relabel, isomorphic
from cert import certify
sys.path.insert(0, os.path.join(HERE, "..", "cell25"))
from realise_saturated import exact_set

def is45(X): return all(len({abs(p - q) for p, q in itertools.combinations(B, 2)}) >= 5 for B in itertools.combinations(X, 4))

confs = []
for l in open(sys.argv[1]):
    if l.strip() and not l.startswith("#"):
        p = l.split(); confs.append((p[0], [tuple(int(x) for x in t.split(".")) for t in p[1:]]))
for (a, A), (b, B) in itertools.combinations(confs, 2): assert not isomorphic(A, B), (a, b)
for name, E in confs:
    n, E = relabel(E)
    ok, summary, _ = certify(E)
    deg = sorted((sum(v in e for e in E) for v in range(n)), reverse=True)
    dels = []
    for i in range(len(E)):
        F = E[:i] + E[i + 1:]; nn, Fr = relabel(F)
        sol = realisable(nn, Fr)
        if sol is not None:
            X = exact_set(nn, sol); APs = sum(1 for p, q, r in itertools.combinations(X, 3) if p + r == 2 * q)
            assert is45(X) and APs == len(Fr); dels.append("real")
        elif realisable(nn, Fr, mono=True) is not None: dels.append("mono-only")
        else: dels.append("STILL-BAD")
    print(name, "n", n, "m", len(E), "deg", deg, "certificate", ok, summary, "edge-deletions", {k: dels.count(k) for k in set(dels)}, flush=True)
