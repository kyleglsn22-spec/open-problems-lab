"""R-3 (idea seat): rerun the R-1 test (conjb_r1_realise.py) on disconnected webs R of slack 1 or 2.

Slack adds over components and every component has slack >= 0 (S1), so a disconnected R of slack <= 2 is a union of
14-point blocks (slack 0) with one slack-1 or slack-2 component, or with two slack-1 components. Pairs may lie inside
a component or across two. Minimum transversals of R are products, and the test is the same as in R-1.
Covered here (data): one block + one slack-2 class up to MAX2 points; one block + one slack-1 class (slack 1);
one block + two slack-1 classes up to MAX1 points; two slack-1 classes up to MAX1 points. Classes: the Q8-free
classes of the near-tight list (blocks: the 9 Q8-free 14-point classes of slack 0).
usage: python3 conjb_r3_disconnected.py [MAX2] [MAX1] [only cases whose name starts with this]
"""
import collections, gzip, itertools, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
MAX2 = int(sys.argv[1]) if len(sys.argv) > 1 else 10
MAX1 = int(sys.argv[2]) if len(sys.argv) > 2 else 10
ONLY = sys.argv[3] if len(sys.argv) > 3 else None
sys.argv = sys.argv[:1]
from aprime_core import H, has_q8
from conjb_r1_realise import search


def classes():
    path = os.path.join(HERE, "..", "tight", "results", "near_tight_classes.log.gz"); seen = set(); out = collections.defaultdict(list)
    for line in gzip.open(path, "rt"):
        if not line.startswith("CLASS"): continue
        head, rest = line.split(")", 1)
        n, m, t = map(int, head.split("(")[1].split(","))
        E = tuple(sorted(tuple(map(int, x.split("."))) for x in rest.split() if x.count(".") == 2 and x[0].isdigit()))
        if (n, E) in seen: continue
        seen.add((n, E)); h = H(n)
        for e in E: h.add(e)
        if not has_q8(h): out[3 * n + m - 9 * t].append((n, E))
    return out


def union(*parts):
    n = 0; E = []
    for m, F in parts:
        E += [tuple(v + n for v in e) for e in F]; n += m
    return n, E


def main():
    cl = classes(); blocks = cl[0]; st = collections.Counter()
    print(f"blocks {len(blocks)}, MAX2 {MAX2}, MAX1 {MAX1}", flush=True)
    s1 = [c for c in cl[1] if c[0] <= MAX1]; s2 = [c for c in cl[2] if c[0] <= MAX2]
    cases = [("block + slack-2", 2, [(b, c) for b in blocks for c in s2]),
             ("block + slack-1", 1, [(b, c) for b in blocks for c in s1]),
             ("two slack-1", 2, [(a, b) for a, b in itertools.combinations_with_replacement(s1, 2)]),
             ("block + two slack-1", 2, [(b, a, c) for b in blocks for a, c in itertools.combinations_with_replacement(s1, 2)])]
    for name, s, combos in cases:
        if ONLY and not name.startswith(ONLY): continue
        hits = 0
        for parts in combos:
            n, E = union(*parts)
            if search(n, E, s): hits += 1; print("HIT", name, parts, flush=True)
        print(f"{name}: {len(combos)} unions, {hits} with a hull-feasible pair choice", flush=True)


if __name__ == "__main__":
    main()
