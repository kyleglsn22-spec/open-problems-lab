"""Two-block test for the slack conjecture (see ../IDEAS.md, card 2).

Glue two slack-0 blocks (14 points, 12 progressions, tau = 6) along a shared progression: the second block is
mapped affinely so that one of its progressions lands on a progression of the first (two orientations).
The union has 25 points and 23 progressions if nothing else coincides. Its transversal number is 11 or less.
tau = 11 would be a 25-point (4,5)-set with largest Sidon subset 14 (14/25 = 0.56 < 4/7), slack 0.

Output: for every pair of blocks, how many gluings reach tau = 11 abstractly, and how many of those are
geometrically valid (4,5)-sets.
"""
import itertools, sys, json
from fractions import Fraction
from blocks import BLOCKS, aps, is45, tau


def glue(A, e, B, f, flip):
    a, _, c = e; a2, _, c2 = f
    num, den = (c - a), (c2 - a2)
    if flip: img = [a * den + (c2 - x) * num for x in B]
    else: img = [a * den + (x - a2) * num for x in B]
    return [x * den for x in A], img


if __name__ == "__main__":
    names = list(BLOCKS); hits = []; summary = {}
    for p, q in itertools.combinations_with_replacement(names, 2):
        A, B = BLOCKS[p], BLOCKS[q]
        cnt = [0, 0, 0]
        for e in aps(A):
            for f in aps(B):
                for flip in (0, 1):
                    X, Y = glue(A, e, B, f, flip)
                    U = sorted(set(X) | set(Y))
                    cnt[0] += 1
                    # abstract union: edges of both blocks on the identified vertex set
                    E = aps(X) + aps(Y)
                    t = tau(len(U), sorted(set(E)))
                    if t >= 11:
                        cnt[1] += 1
                        ok = len(U) == 25 and is45(U)
                        if ok:
                            t2 = tau(25, aps(U)); m2 = len(aps(U))
                            cnt[2] += 1
                            hits.append((p, q, e, f, flip, t2, m2, U))
                            print("VALID", p, q, e, f, flip, "tau", t2, "m", m2, U, flush=True)
        summary[f"{p}-{q}"] = cnt
        print(p, q, "gluings", cnt[0], "abstract tau>=11:", cnt[1], "valid (4,5):", cnt[2], flush=True)
    print("TOTAL valid hits:", len(hits))
