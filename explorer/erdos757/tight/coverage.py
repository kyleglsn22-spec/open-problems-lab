"""Cross-check of the near-tight scan: every class marked REAL contains none of the listed forbidden configurations
(sanity: a realisable structure cannot contain a certified one), and every non-realisable class contains at least one.
Prints, per cell, how many bad classes contain each configuration (first match in list order).
Usage: python3 coverage.py minimal_list.txt NAMES(comma) LOG..."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tight import contains
L = {}
for l in open(sys.argv[1]):
    if l.startswith("#"): continue
    p = l.split(); L[p[0]] = [tuple(int(x) for x in t.split(".")) for t in p[4:]]
names = sys.argv[2].split(","); F = [(n, L[n]) for n in names]
cells = {}
seen = set()
for f in sys.argv[3:]:
    for l in open(f):
        if not l.startswith("CLASS"): continue
        head, rest = l.split(")", 1); cell = head[6:] + ")"; toks = rest.split()
        k = int(toks[0]); verdict = toks[1]
        if (cell, k) in seen: continue
        seen.add((cell, k))
        E = [tuple(int(x) for x in t.split(".")) for t in toks if t.count(".") == 2]
        c = cells.setdefault(cell, {"REAL": 0, "BAD": 0, "by": {}})
        hit = next((n for n, X in F if contains(E, X)), None)
        if verdict == "REAL":
            assert hit is None, ("REAL class contains", hit, cell, k); c["REAL"] += 1
        else:
            assert hit is not None, ("uncovered bad class", cell, k); c["BAD"] += 1; c["by"][hit] = c["by"].get(hit, 0) + 1
for cell, c in cells.items(): print(cell, "real", c["REAL"], "bad", c["BAD"], "covered by", c["by"])
