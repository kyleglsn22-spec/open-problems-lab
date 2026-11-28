"""Explicit counterexample to the NCI conjecture: Wilhelm's lattice P_{p,m} for p = 79 with w = 13 and an explicit
marking. Checks (exact integer arithmetic):
  (1) |m(l)| = w for every line, and every point is marked for at most d = 14 lines;
  (2) for every s in [k, 2k-2] (k = 161) some integer t >= 2 has
        2t(p+1)(s-p) - s(s-1) > d*s*t(t-1),
      which with the secant bound (see README) rules out an admissible set of size s;
  (3) C(w,2) = p-1, so the p-1 level-2 elements of each line use all pairs of its marked points.
usage: python3 explicit.py [p] [w] [k | left]"""
import sys, itertools
from collections import Counter

def lines(p):
    for a in range(p):
        for b in range(p):
            yield ('n', a, b), [(x, (a * x + b) % p) for x in range(p)]
    for c in range(p):
        yield ('v', c), [(c, y) for y in range(p)]

def marking(p, w):
    """m(y = ax+b) = points with (x - a) mod p in [0, w); m(x = c) = points with y in [0, w)."""
    m = {}
    for name, l in lines(p):
        if name[0] == 'n':
            m[name] = {q for q in l if (q[0] - name[1]) % p < w}
        else:
            m[name] = {q for q in l if q[1] < w}
    return m

def window_ok(p, d, k):
    bad = []
    for s in range(k, 2 * k - 1):
        if not any(2 * t * (p + 1) * (s - p) - s * (s - 1) > d * s * t * (t - 1) for t in range(2, 2 * p)):
            bad.append(s)
    return bad

if __name__ == '__main__':
    p = int(sys.argv[1]) if len(sys.argv) > 1 else 79
    w = int(sys.argv[2]) if len(sys.argv) > 2 else 13
    left = len(sys.argv) > 3 and sys.argv[3] == 'left'
    k = int(sys.argv[3]) if len(sys.argv) > 3 and not left else 161
    m = marking(p, w)
    assert len(m) == p * p + p and all(len(v) == w for v in m.values())
    deg = Counter(q for v in m.values() for q in v)
    assert len(deg) == p * p
    d = max(deg.values())
    print(f"p={p} w={w}: every line has {w} marked points; points marked by {sorted(Counter(deg.values()).items())} lines; d={d}")
    assert w * (w - 1) // 2 >= p - 1 and p - w >= 2
    print(f"C(w,2)={w*(w-1)//2} vs p-1={p-1}; unmarked points per line: {p-w}")
    if left:   # left-linear da-trees: states change by <= 1 point per step, so one forbidden size suffices
        ss = [s for s in range(p + 1, p * p)
              if any(2 * t * (p + 1) * (s - p) - s * (s - 1) > d * s * t * (t - 1) for t in range(2, 2 * p))]
        print(f"left-linear: forbidden sizes {ss[0]}..{ss[-1]} ({len(ss)} sizes)" if ss else "left-linear: no forbidden size")
    else:
        bad = window_ok(p, d, k)
        print(f"window [{k},{2*k-2}]: " + ("criterion holds for every s" if not bad else f"FAILS at s={bad[:5]}..."))
    print(f"lattice P_(p,m) has p^3+2p^2+2 = {p**3 + 2*p*p + 2} elements")
