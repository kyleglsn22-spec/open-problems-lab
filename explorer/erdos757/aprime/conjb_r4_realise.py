"""R-4 (idea seat): the realisation test of R-1 for every smallest single-piece survivor, on a class list.

Necessary conditions only. For a copy F (F7 or Q8), a door set (t links, one per door) and a piece slack s:
  lower bounds  9 c(U_D) >= a(D) + s + t + 2 for every door set D (exact formula; U_D = links with door not in D),
  upper bounds  c(U) <= (s + 4|U| - 1) / 9 for U nonempty ((V)), and (P): c({i}) >= 1 for some i needs s >= 6,
                for two i needs s >= 7.
both closed under monotonicity of c. The pairs P_i are pairs of points of R not inside an R-edge, distinct.
c(U) <= j iff some transversal of R of size tau + j meets every pair of U, so each pair is encoded by its masks over
the transversals of sizes tau, ..., tau + J. A depth-first search assigns pairs to the doors in order and checks every
bound as soon as all its links are assigned.
Cases: F7 t = 5, s = 3 (all six door sets); F7 t = 6, s = 2 (as R-1); Q8 t = 6, s = 7. Classes: a pickle of
(n, edges) for connected Q8-free members of C (make_classes_pkl.py), with s(R) equal to the case slack.
usage: python3 conjb_r4_realise.py CLASSES.pkl
"""
import collections, itertools, os, pickle, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from conjb_doorlp import F7, Q8, tau_with, subsets


def bounds(E, n, W, used, s):
    t = len(used); L = tuple(used)
    lo = {U: 0 for U in subsets(L)}; hi = {U: len(U) for U in subsets(L)}
    for D in subsets(L):
        U = tuple(i for i in L if i not in D)
        need = -(-(W - 9 * tau_with(n, E, D) + s + t + 2) // 9)
        lo[U] = max(lo[U], need)
    for U in subsets(L):
        if U: hi[U] = min(hi[U], (s + 4 * len(U) - 1) // 9)
    if s < 6:
        for i in L: hi[(i,)] = 0
    for U in subsets(L):   # monotone closure
        for V in subsets(L):
            if set(U) <= set(V): lo[V] = max(lo[V], lo[U]); hi[U] = min(hi[U], hi[V])
    return lo, hi


def transversals(n, E, size):
    em = [sum(1 << v for v in e) for e in E]
    return [sum(1 << v for v in T) for T in itertools.combinations(range(n), size)
            if all(sum(1 << v for v in T) & m for m in em)]


def tau(n, E):
    for k in range(n + 1):
        if transversals(n, E, k): return k


def search(n, E, used, lo, hi, s):
    L = tuple(used); tR = tau(n, E)
    J = max(max(lo.values()) - 1, max(v for U, v in hi.items() if v < len(U)) if any(v < len(U) for U, v in hi.items() if U) else 0, 0)
    fams = [transversals(n, E, tR + j) for j in range(J + 1)]
    cov = {tuple(sorted(p)) for e in E for p in itertools.combinations(e, 2)}
    sig = collections.Counter()
    for a, b in itertools.combinations(range(n), 2):
        if (a, b) in cov: continue
        sig[tuple(sum(1 << k for k, T in enumerate(F) if (T >> a) & 1 or (T >> b) & 1) for F in fams)] += 1
    K = list(sig)
    checks = {i: [U for U in subsets(L) if U and U[-1] == L[i]] for i in range(len(L))}
    pos = {d: i for i, d in enumerate(L)}
    def cle(U, asg, j):   # c(U) <= j ?
        if j >= len(U): return True
        if j < 0: return False
        if j > J: return True
        m = -1
        for d in U: m &= asg[pos[d]][j]
        return m != 0
    def dfs(asg, used_sig):
        i = len(asg)
        if i == len(L): return list(asg)
        for k in K:
            if used_sig[k] >= sig[k]: continue
            asg.append(k); used_sig[k] += 1
            ok = all(cle(U, asg, hi[U]) and not cle(U, asg, lo[U] - 1) for U in checks[i])
            if ok:
                r = dfs(asg, used_sig)
                if r: return r
            asg.pop(); used_sig[k] -= 1
        return None
    return dfs([], collections.Counter())


def main():
    cl = pickle.load(open(sys.argv[1], 'rb'))
    cases = [("F7", F7, 7, 26, u, 3) for u in itertools.combinations(range(1, 7), 5)] + \
            [("F7", F7, 7, 26, tuple(range(1, 7)), 2), ("Q8", Q8, 8, 30, (0, 1, 2, 3, 4, 7), 7)]
    byslack = collections.defaultdict(list)
    for n, E in cl:
        E = [tuple(e) for e in E]
        byslack[3 * n + len(E) - 9 * tau(n, E)].append((n, E))
    for name, F, nf, W, used, s in cases:
        lo, hi = bounds(F, nf, W, used, s)
        hits = 0
        for n, E in byslack[s]:
            r = search(n, E, used, lo, hi, s)
            if r: hits += 1; print("HIT", name, used, s, n, E, flush=True)
        print(f"{name} doors {used} s = {s}: {len(byslack[s])} classes of slack {s}, {hits} hits", flush=True)


if __name__ == "__main__":
    main()
