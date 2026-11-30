"""Filter gadlib output to gadgets whose internal cycles avoid the forbidden lengths; dedupe by signature
(t, internal, P01, P02, P12 up to permutation of terminals), keeping one representative (graph6, X).
usage: gadlib ... | python3 mklib.py 4,8,16 > lib.txt   ; adds the trivial 1-vertex gadget."""
import sys
F = [int(x) for x in sys.argv[1].split(',')]
fm = sum(1 << f for f in F)
seen = {}
seen[(1, 0, (1, 1, 1))] = ('-', -1, (1, 1, 1))
for l in sys.stdin:
    p = l.split()
    t, i = int(p[0]), int(p[1], 16)
    if i & fm: continue
    P = tuple(int(x, 16) for x in p[2:5])
    key = (t, i, tuple(sorted(P)))
    if key not in seen: seen[key] = (p[5], int(p[6]), P)
for (t, i, _), (g6, X, P) in sorted(seen.items()):
    print(t, '%x' % i, ' '.join('%x' % x for x in P), g6, X)
