#!/usr/bin/env python3
"""Cut the cubic search on n vertices into helper chunks, using measured shard times
at a smaller size (logs/n50-shards.txt) scaled by the observed growth per 2 vertices.

usage: plan.py N [--growth 2.56] [--unit 900] [--chunk 3600] [--base logs/n48-shards.txt]
Prints one line per chunk: the hunt64.py arguments and the predicted seconds.
"""
import argparse, math, re

ap = argparse.ArgumentParser()
ap.add_argument("n", type=int)
ap.add_argument("--growth", type=float, default=2.66)
ap.add_argument("--unit", type=float, default=600, help="max predicted seconds for one resumable unit")
ap.add_argument("--chunk", type=float, default=3600, help="target predicted seconds per chunk")
ap.add_argument("--base", default="logs/n50-shards.txt")
ap.add_argument("--overhead", type=float, default=1.05, help="cost factor of a sub-split")
a = ap.parse_args()

cost, basen = {}, None
for line in open(a.base):
    m = re.search(r"n=(\d+) .*res=(\d+) .*secs=([\d.]+)", line)
    if m:
        basen = int(m.group(1))
        cost[int(m.group(2))] = max(float(m.group(3)), 0.05)
f = a.growth ** ((a.n - basen) / 2)
pred = {r: c * f for r, c in cost.items()}

chunks = []      # (shard list, sub or None, predicted)
light = []
for r in range(256):
    p = pred[r]
    if p > a.unit:
        M = 1
        while p * a.overhead / M > a.unit:
            M *= 2
        per = p * a.overhead / M
        k_per_chunk = max(1, int(a.chunk // per))
        # spread the M pieces evenly over the chunks
        nch = math.ceil(M / k_per_chunk)
        bounds = [round(i * M / nch) for i in range(nch + 1)]
        for k0, k1 in zip(bounds, bounds[1:]):
            chunks.append(([r], (22, M, k0, k1), per * (k1 - k0)))
    else:
        light.append(r)
# pack the light shards greedily, in order
cur, cur_t = [], 0.0
for r in light:
    if cur and cur_t + pred[r] > a.chunk:
        chunks.append((cur, None, cur_t)); cur, cur_t = [], 0.0
    cur.append(r); cur_t += pred[r]
if cur:
    chunks.append((cur, None, cur_t))


def fmt(rs):
    parts, i = [], 0
    while i < len(rs):
        j = i
        while j + 1 < len(rs) and rs[j + 1] == rs[j] + 1:
            j += 1
        parts.append(str(rs[i]) if i == j else "%d:%d" % (rs[i], rs[j] + 1))
        i = j + 1
    return ",".join(parts)


tot = 0
for i, (rs, sub, t) in enumerate(chunks):
    tot += t
    res = fmt(rs)
    s = "" if sub is None else " --sub %d:%d:%d:%d" % sub
    print("c%02d --n %d --res %s%s --log explorer/erdos64/logs/n%d-c%02d.json  # ~%.0f min" % (i, a.n, res, s, a.n, i, t / 60))
print("# %d chunks, predicted total %.1f CPU hours (scale factor %.1f from n=%d)" % (len(chunks), tot / 3600, f, basen))
