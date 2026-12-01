"""Conjecture M3, OUT form (idea seat, on-call 44): for H in Q and X a set of pairwise non-adjacent points,
    9 tau_X(H) <= 3n + m + sum over x in X of (2 d(x) - 3),
where tau_X is the least size of a transversal avoiding X. (X = empty is A'.)

Check: for each class, tau_X for every X at once by a subset-min transform: f[A] = least transversal inside A.
Modes:
  enum NMAX [KMAX]  all connected members of Q with at most NMAX points (enumeration of forced_vertices.py), X with
                    |X| <= KMAX (default: all X);
  near SMAX NMAX    the near-tight log (Q8-free, connected, slack 0..2, up to 28 points) restricted to slack <= SMAX
                    and at most NMAX points, all X.
Prints violations, and the tight cases (equality) with |X| >= 1 and X minimal among tight sets of that class.
usage: python3 m3_check.py enum 12 3 | python3 m3_check.py near 2 19   [--leaf0: weight max(2d-3, 0)]
       [--merge: hosts = merge two non-adjacent leaves of each class into one point, X must contain it]
"""
import collections, os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)


def check(n, E, kmax=None, leaf0=False, must=None):
    N = 1 << n; masks = np.arange(N, dtype=np.int64)
    trans = np.ones(N, dtype=bool)
    for e in E:
        em = sum(1 << v for v in e); trans &= (masks & em) != 0
    pc = np.zeros(N, dtype=np.int64)
    for v in range(n): pc += (masks >> v) & 1
    f = np.where(trans, pc, 99)
    for v in range(n):  # f[A] = min over B subset of A
        bit = 1 << v; has = (masks & bit) != 0
        f[has] = np.minimum(f[has], f[masks[has] ^ bit])
    deg = [sum(1 for e in E if v in e) for v in range(n)]
    adjm = [0] * n
    for e in E:
        for v in e: adjm[v] |= sum(1 << x for x in e if x != v)
    indep = np.ones(N, dtype=bool); w = np.zeros(N, dtype=np.int64)
    for v in range(n):
        has = ((masks >> v) & 1).astype(bool)
        indep &= ~(has & ((masks & adjm[v]) != 0)); w += np.where(has, max(2 * deg[v] - 3, 0) if leaf0 else 2 * deg[v] - 3, 0)
    if kmax is not None: indep &= pc <= kmax
    if must is not None: indep &= ((masks >> must) & 1).astype(bool)
    tauX = f[(N - 1) ^ masks]
    lhs = 9 * tauX; rhs = 3 * n + len(E) + w
    ok = indep & (tauX < 99)
    viol = np.nonzero(ok & (lhs > rhs))[0]
    tight = np.nonzero(ok & (lhs == rhs) & (pc >= 1))[0]
    # minimal tight X (no proper tight subset)
    ts = set(int(x) for x in tight)
    mint = [x for x in ts if not any((y & x) == y and y != x for y in ts)]
    return [int(x) for x in viol], mint, deg


def bits(x): return [v for v in range(x.bit_length()) if x >> v & 1]


def main():
    leaf0 = "--leaf0" in sys.argv; merge = "--merge" in sys.argv
    sys.argv = [a for a in sys.argv if a not in ("--leaf0", "--merge")]
    mode = sys.argv[1]; nviol = ntight = ncl = 0; tight_by = collections.Counter(); examples = []
    if mode == "enum":
        nmax = int(sys.argv[2]); kmax = int(sys.argv[3]) if len(sys.argv) > 3 else None
        sys.argv = [sys.argv[0], str(nmax)]
        import forced_vertices as FV
        classes = FV.enumerate_classes()
    else:
        smax, nmax = int(sys.argv[2]), int(sys.argv[3]); kmax = None
        sys.argv = [sys.argv[0], "0"]
        from co_opt import near_tight
        from aprime_core import alpha
        classes = []
        for n, E in near_tight():
            if n > nmax: continue
            s = 3 * n + len(E) - 9 * (n - alpha(n, E))
            if s <= smax: classes.append((n, E))
    work = []
    for n, E in classes:
        if not merge: work.append((n, list(E), None)); continue
        # merge two non-adjacent leaves a, b into one point (b removed); keep if still in Q
        from aprime_core import H as HH, has_f7, has_q8
        deg = [sum(1 for e in E if v in e) for v in range(n)]
        leaves = [v for v in range(n) if deg[v] == 1]
        for a_, b_ in __import__("itertools").combinations(leaves, 2):
            if any(a_ in e and b_ in e for e in E): continue
            relab = {v: (a_ if v == b_ else (v if v < b_ else v - 1)) for v in range(n)}
            ya = relab[a_]; E2 = [tuple(sorted(relab[x] for x in e)) for e in E]
            h = HH(n - 1); ok = True
            for e in E2:
                if not (h.linear_ok(e) and h.sparse_ok(e)): ok = False; break
                h.add(e)
            if ok and not has_f7(h) and not has_q8(h): work.append((n - 1, E2, ya))
    print("hosts:", len(work))
    for n, E, must in work:
        ncl += 1
        viol, mint, deg = check(n, list(E), kmax, leaf0, must)
        for x in viol:
            nviol += 1
            if nviol <= 30: print("VIOLATION", n, list(E), "X =", bits(x))
        for x in mint:
            ntight += 1; tight_by[len(bits(x))] += 1
            if len(bits(x)) >= 2 and len(examples) < 40:
                examples.append((n, list(E), bits(x), [deg[v] for v in bits(x)]))
    print(f"mode {mode} {sys.argv[1:]}: classes {ncl}, violations {nviol}")
    print("minimal tight X by size:", dict(sorted(tight_by.items())))
    for ex in examples: print("TIGHT |X|>=2:", ex)


if __name__ == "__main__":
    main()
