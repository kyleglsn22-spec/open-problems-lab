"""Job (a) data, idea-seat request R3/Q4: local replacements in the classes with no unblocked D2 move.

For a class H: every point set U with 1 <= |U| <= 3, containing a point of degree >= 3, and connected through edges
of H. Delete U (and every edge meeting U), then add k <= 2 new edges, each a triple inside N(U) (points outside U that
share an edge with U), keeping linearity. If the result H'' is in Q, gain = s(H) - s(H'') = 3|U| + e(U) - k - 9 delta
with delta = tau(H) - tau(H''). Lists moves with gain >= 0, by type (|U|, degrees in U, e(U), k, gain).
usage: python3 joba_r3.py
"""
import collections, itertools, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from aprime_core import H, has_q8, has_f7, alpha
from joba_d2 import sparse_ok

CLASSES = [
 (14, ((0, 2, 7), (0, 4, 8), (1, 3, 6), (1, 5, 9), (2, 8, 12), (3, 9, 13), (4, 10, 12), (5, 11, 13), (6, 9, 10), (6, 11, 12), (7, 8, 11), (7, 10, 13))),
 (14, ((0, 2, 10), (0, 4, 7), (1, 3, 9), (1, 5, 8), (2, 11, 13), (3, 12, 13), (4, 10, 11), (5, 9, 12), (6, 7, 10), (6, 8, 9), (6, 11, 12), (7, 8, 13))),
 (12, ((0, 1, 2), (0, 6, 7), (1, 8, 10), (2, 9, 11), (3, 8, 9), (3, 10, 11), (4, 6, 10), (4, 7, 8), (5, 6, 11), (5, 7, 9))),
 (12, ((0, 1, 9), (0, 3, 6), (1, 8, 11), (2, 4, 7), (2, 10, 11), (3, 9, 11), (4, 8, 10), (5, 6, 9), (5, 7, 10), (6, 7, 8))),
 (12, ((0, 3, 8), (0, 4, 6), (1, 2, 9), (1, 5, 7), (2, 7, 10), (3, 9, 11), (4, 8, 11), (5, 10, 11), (6, 7, 9), (6, 8, 10))),
]


def slack(n, E): return 3 * n + len(E) - 9 * (n - alpha(n, E))


def inQ(n, E):
    h = H(n)
    for e in E:
        if any(len(set(e) & set(f)) >= 2 for f in E if f != e): return False
        h.add(e)
    return sparse_ok(n, E) and not has_f7(h) and not has_q8(h)


def main():
  for n, E in CLASSES:
      s0 = slack(n, E); d = collections.Counter(v for e in E for v in e); found = collections.Counter(); ex = {}
      nb = {v: {x for e in E if v in e for x in e} - {v} for v in range(n)}
      Us = set()
      for r in (1, 2, 3):
          for U in itertools.combinations(range(n), r):
              if max(d[v] for v in U) < 3: continue
              # connected via edges
              comp = {U[0]}
              for _ in range(r):
                  comp |= {u for u in U if nb[u] & comp}
              if comp != set(U): continue
              Us.add(U)
      for U in sorted(Us):
          keep = [x for x in range(n) if x not in U]; idx = {x: i for i, x in enumerate(keep)}
          E2 = [tuple(sorted(idx[x] for x in f)) for f in E if not set(f) & set(U)]
          eU = len(E) - len(E2); N = sorted(idx[x] for x in set().union(*(nb[u] for u in U)) - set(U))
          n2 = len(keep)
          cands = [t for t in itertools.combinations(N, 3) if not any(len(set(t) & set(f)) >= 2 for f in E2)]
          for k in (0, 1, 2):
              for add in itertools.combinations(cands, k):
                  if k == 2 and len(set(add[0]) & set(add[1])) >= 2: continue
                  E3 = E2 + list(add)
                  gain = s0 - slack(n2, E3)
                  if gain < 0: continue
                  if not inQ(n2, E3): continue
                  key = (len(U), tuple(sorted(d[v] for v in U)), eU, k, gain)
                  found[key] += 1; ex.setdefault(key, (U, add))
      print(f"== n={n} slack {s0}: moves with gain >= 0 and H'' in Q, by (|U|, degrees, e(U), k, gain):")
      for kk, c in sorted(found.items()): print("   ", kk, c, "e.g. U, new edges (relabelled):", ex[kk])
      if not found: print("    none")


if __name__ == '__main__':
    main()
