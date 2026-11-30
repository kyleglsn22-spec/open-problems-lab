"""Complete list of edge-minimal forbidden configurations in class C up to N points.
A configuration H in C is MONO-BAD if every middle choice is killed by a same middle, a forced collision, a forced
4-point sum or a forced AP sharing two points with an edge (cert.py gives the certificate); then H is not contained, as
a sub-hypergraph, in the progressions of any real (4,5)-set. It is edge-minimal if deleting any single edge leaves a
configuration that is not MONO-BAD. Minimal MONO-BAD configurations are connected (forced relations across components
cannot arise: the solution space is a product and each factor contains translations and scalings), so it suffices to scan
connected members of C, which ../cell25/engine.py enumerates completely for n ≤ 30 (all cells with I11 slack ≥ 0, D = 4
is the largest possible degree for n ≤ 10; for n = 11, 12 we use D = 5).
Usage: CELLS=<dir> python3 census_min.py NMAX [NMIN]"""
import sys, os
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, "..", "cell25"))
import engine
from tight import realisable, relabel

NMAX = int(sys.argv[1]); NMIN = int(sys.argv[2]) if len(sys.argv) > 2 else 3
engine.CELLS = os.environ.get("CELLS", engine.CELLS)
ONLYCELLS = bool(os.environ.get("ONLYCELLS"))  # just build the cell files
SH = tuple(int(x) for x in os.environ["SHARD"].split("/")) if os.environ.get("SHARD") else None  # "i/k"
for n in range(NMIN, NMAX + 1):
    D = (n - 1) // 2
    tot = bad = 0; mins = []
    for m in range((n - 1 + 1) // 2, n - 1):
        for t in range(0, n):
            if 3 * n + 2 * m - 11 * t < 0 or 17 * t > 5 * n + 3 * m: continue
            for E in engine.cell(n, m, t, D):
                E = [tuple(sorted(e)) for e in E]; tot += 1
                if ONLYCELLS or (SH and tot % SH[1] != SH[0]): continue
                if realisable(n, E, mono=True) is not None: continue
                bad += 1
                if all(realisable(*relabel(E[:i] + E[i + 1:]), mono=True) is not None for i in range(len(E))):
                    mins.append((m, t, E))
                    print("MINIMAL n", n, "m", m, "t", t, " ".join("%d.%d.%d" % e for e in E), flush=True)
    print("SIZE n", n, "connected C-members", tot, "mono-bad", bad, "minimal", len(mins), flush=True)
