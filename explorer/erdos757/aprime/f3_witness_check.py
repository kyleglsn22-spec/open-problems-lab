"""Independent check of the 27-point slack-7 witness from results/f3_hunt_seed13_witness.log.
Plain branching min-transversal (no SAT, no alpha routine), plus the shared class test build().
usage: python3 f3_witness_check.py"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from f3_hunt import build, connected
E = [(0, 1, 3), (0, 2, 22), (0, 25, 26), (1, 22, 25), (2, 3, 23), (2, 24, 25), (3, 4, 7), (4, 5, 8), (4, 6, 18),
     (4, 21, 23), (5, 7, 20), (5, 18, 21), (6, 8, 19), (6, 20, 21), (8, 9, 12), (9, 10, 13), (9, 11, 14), (9, 17, 19),
     (10, 12, 16), (10, 14, 17), (11, 13, 15), (11, 16, 17), (14, 15, 16), (18, 19, 20), (22, 23, 24)]
n = 27


def mt(chosen, best):
    """least transversal size containing `chosen`, by branching on the first uncovered edge"""
    unc = [e for e in E if not set(e) & chosen]
    if not unc: return len(chosen)
    if len(chosen) + 1 >= best: return best
    for v in unc[0]:
        best = min(best, mt(chosen | {v}, best))
    return best


t = mt(frozenset(), n)
forced = [v for v in range(n) if mt(frozenset({v}), t + 1) > t]
print('in Q:', build(n, E) is not None, ' connected:', connected(n, E), ' m =', len(E), ' tau =', t,
      ' slack =', 3 * n + len(E) - 9 * t, ' forced points:', forced)
