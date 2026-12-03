#!/usr/bin/env python3
"""Whole-size coverage check for the Erdős #64 cubic search (added by the 2026-12-02 review).

Per-PR audits check that each log matches its issue. This script checks the other direction:
for a vertex count n, do ALL the logs in logs/ together tile the full search tree exactly once?

  python3 explorer/erdos64/coverage.py 54 56 58 60 62 64 [--extra review/gapfill-2026-12-02.jsonl]

The tree is cut into 256 top shards (vertex 14); a shard may be cut at vertex 22 into M pieces
(--sub), and a piece again at a deeper vertex into M2 parts (--sub2). A size is COMPLETE when every
shard is covered by exactly one of: the whole shard, all M pieces, or (per piece) all M2 parts,
using only finished units ("done" entries; partial/unfinished units do not count).
"""
import collections, glob, json, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))


def parse_res(s):
    out = []
    for p in str(s).split(","):
        if ":" in p:
            a, b = p.split(":"); out += range(int(a), int(b))
        else:
            out.append(int(p))
    return out


def units_for(n, extra):
    units, notes = collections.Counter(), []
    for f in sorted(glob.glob(os.path.join(HERE, "logs", "n%d-*.json" % n))):
        L = json.load(open(f)); P = L["params"]; name = os.path.basename(f)
        if P["n"] != n or P.get("split_level") != 14 or P.get("split_mod") != 256:
            notes.append("%s: unexpected params" % name); continue
        if L.get("hits"):
            notes.append("%s: HITS %s" % (name, L["hits"]))
        if not L.get("complete"):
            notes.append("%s: unfinished (%d units done)" % (name, len(L["done"])))
        sub, sub2 = P.get("sub"), P.get("sub2")
        for d in L["done"]:
            if d["accepted"] or d["hits"]:
                notes.append("%s: accepted graph in unit %s" % (name, d))
            units[(d["res"],
                   None if sub is None else (sub["level"], sub["mod"], d["sub"]),
                   None if sub2 is None else (sub2["level"], sub2["mod"], d["sub2"]))] += 1
    for path in extra:
        for line in open(path):
            e = json.loads(line)
            if e["n"] != n:
                continue
            g, a = e["unit"], e["cubgen_args"].split()
            S = [x for i, x in enumerate(a) if i and a[i - 1] == "-S"]
            S = [tuple(int(v) for v in s.split(":")) for s in S]
            key = (g[0], S[0] if S else None, S[1] if len(S) > 1 else None)
            if e["accepted"] or e["hits"]:
                notes.append("extra: accepted graph %s" % e)
            units[key] += 1
    return units, notes


def check(n, extra):
    units, notes = units_for(n, extra)
    by = collections.defaultdict(list)
    for k, c in units.items():
        by[k[0]].append(k)
        if c > 1:
            notes.append("unit counted twice: %s" % (k,))
    gaps, clash = [], []
    for r in range(256):
        ks = by.get(r, [])
        if not ks:
            gaps.append("shard %d" % r); continue
        if any(k[1] is None for k in ks):
            if len(ks) > 1: clash.append("shard %d whole and in pieces" % r)
            continue
        lm = {k[1][:2] for k in ks}
        if len(lm) > 1:
            clash.append("shard %d cut two ways %s" % (r, lm)); continue
        lvl, M = lm.pop()
        for p in range(M):
            pk = [k for k in ks if k[1][2] == p]
            if not pk:
                gaps.append("shard %d piece %d/%d" % (r, p, M)); continue
            if any(k[2] is None for k in pk):
                if len(pk) > 1: clash.append("shard %d piece %d whole and in parts" % (r, p))
                continue
            lm2 = {k[2][:2] for k in pk}
            if len(lm2) > 1:
                clash.append("shard %d piece %d cut two ways" % (r, p)); continue
            l2, M2 = lm2.pop(); have = {k[2][2] for k in pk}
            gaps += ["shard %d piece %d/%d part %d/%d" % (r, p, M, j, M2) for j in range(M2) if j not in have]
    status = "COMPLETE" if not gaps and not clash and not any("HIT" in x or "accepted" in x for x in notes) else "NOT COMPLETE"
    print("n=%d: %s  (%d finished units, %d missing, %d clashes)" % (n, status, sum(units.values()), len(gaps), len(clash)))
    by_shard = collections.Counter(g.split()[1] for g in gaps)
    if gaps:
        print("   missing, by top shard:", dict(by_shard))
    for x in clash + [x for x in notes if "unfinished" not in x]:
        print("  ", x)
    return gaps


if __name__ == "__main__":
    args, extra = sys.argv[1:], []
    if "--extra" in args:
        i = args.index("--extra"); extra = [os.path.join(HERE, args[i + 1])]; del args[i:i + 2]
    for n in args:
        check(int(n), extra)
