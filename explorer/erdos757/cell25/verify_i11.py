"""Re-verify inequality B = I11 (11 tau <= 3n + 2m) on class C, size by size, with this lab's own engine.
For n = 3, 4, ..., NMAX in increasing order: every cell (n, m, t) with negative slack, m <= n - 2 and the Henning-Yeo guard
must be empty. A violator X of minimal size has slack s <= -1; deleting a vertex of maximum degree d gives total slack
S' = s + 8 - 2d (tp = t - 1) or s - 3 - 2d < 0 (tp = t), so d <= 3: D = 3 covers every violator. The recursion uses I11 only
for components with fewer than n vertices, which the earlier sizes of this same run have verified.
Usage: python3 verify_i11.py NMIN NMAX   (resumable: finished cells are files in CELLS; run sizes in order)
Prints one line per checked cell and 'I11 VERIFIED n=...' per size, or 'VIOLATOR' with the classes."""
import sys, engine
nmin, nmax = int(sys.argv[1]), int(sys.argv[2])
for n in range(nmin, nmax + 1):
    bad = 0; cnt = 0
    for m in range(1, n - 1):
        for t in range(1, m + 1):
            if engine.slack(n, m, t) >= 0 or 17 * t > 5 * n + 3 * m or n > 2 * m + 1: continue
            cnt += 1
            r = engine.cell(n, m, t, 3, verify=True)
            print("CHECK", (n, m, t, 3), "slack", engine.slack(n, m, t), "classes", len(r), flush=True)
            if r: bad += 1; print("VIOLATOR", (n, m, t), r, flush=True)
    print(("I11 VERIFIED n=%d (%d negative cells, all empty)" % (n, cnt)) if not bad else "I11 FAILS n=%d" % n, flush=True)
