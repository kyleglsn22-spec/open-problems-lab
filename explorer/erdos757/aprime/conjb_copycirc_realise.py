"""Realisation test for the copy + circuit case with one outside piece (DOORS.md section 18; data only).

Setting (DOORS.md sections 14, 16, 17): F = F7 {012, 034, 056, 135, 246} on P, efx = 135, s(H+) = -2, the outside R
is a single connected piece N of slack s (no blocks), and every link is a one-door link d a b with a, b in N, so it
is a *pair demand* on N. With t links, c(E) = least extra cost (over tau(N)) of a transversal of N meeting the pairs
of the links at doors in E. Exact facts used (all from the exact formulas, no relaxation):
  H+ :  min_D tau_F(D) + c(E(D)) = (28 + s + t) / 9                        (s(H+) = -2)
  L  :  min_D tau_{F-efx}(D) + c(E(D)) = (20 + s + t) / 9                  (s(L) = 6)
        and for x in X: min over D containing x of the same is >= that + 1 (x forced in L)
  (V):  c(U) <= (s + 4|U| - 1) / 9 for every nonempty set U of links (leaf form; at most 8 new points).
Pairs: two points of N not inside an N-edge; distinct links use distinct pairs (linearity).
For each slack-s class N in the list and each door multiset, a depth-first search assigns pairs door by door and
checks every bound as soon as its links are assigned. Survivors ("HIT") are then checked for L sparse
(e[S] <= |S| - 2 for |S| >= 2) and F7/Q8-free.
usage: python3 conjb_copycirc_realise.py CLASSES.pkl [s=1] [nmax=12]
"""
import collections, itertools, os, pickle, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from conjb_doorlp import F7, Q8, tau_with, subsets

K = [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5), (2, 4, 6)]
KL = [e for e in K if e != (1, 3, 5)]
X = (1, 3, 5)
ARGS = dict(a.split('=') for a in sys.argv[2:] if '=' in a)
S = int(ARGS.get('s', 1)); NMAX = int(ARGS.get('nmax', 12))


def transversals(n, E, size):
    em = [sum(1 << v for v in e) for e in E]
    out = []
    for T in itertools.combinations(range(n), size):
        b = sum(1 << v for v in T)
        if all(b & m for m in em): out.append(b)
    return out


def tau(n, E):
    k = 0
    while not transversals(n, E, k): k += 1
    return k


def bounds(doors, s):
    """doors: tuple of door labels, one entry per link (repeats allowed). Links are indexed 0..t-1."""
    t = len(doors); L = tuple(range(t))
    hp = (28 + s + t) // 9; hl = (20 + s + t) // 9
    lo = {U: 0 for U in subsets(L)}; hi = {U: len(U) for U in subsets(L)}
    for D in subsets(tuple(range(7))):
        U = tuple(i for i in L if doors[i] not in D)
        lo[U] = max(lo[U], hp - tau_with(7, K, D), hl - tau_with(7, KL, D))
        if any(x in D for x in X): lo[U] = max(lo[U], hl + 1 - tau_with(7, KL, D))
    for U in subsets(L):
        if U: hi[U] = min(hi[U], (s + 4 * len(U) - 1) // 9)
    for U in subsets(L):
        for V in subsets(L):
            if set(U) <= set(V): lo[V] = max(lo[V], lo[U]); hi[U] = min(hi[U], hi[V])
    return lo, hi, hp, hl


DS = list(subsets(tuple(range(7))))
TK = {D: tau_with(7, K, D) for D in DS}; TKL = {D: tau_with(7, KL, D) for D in DS}


def exact_ok(doors, cfun, hp, hl):
    t = len(doors)
    def val(G, D): return (TK if G is K else TKL)[D] + cfun(tuple(i for i in range(t) if doors[i] not in D))
    Ds = DS
    if min(val(K, D) for D in Ds) != hp: return False
    if min(val(KL, D) for D in Ds) != hl: return False
    return all(min(val(KL, D) for D in Ds if x in D) >= hl + 1 for x in X)


def search(n, E, doors, lo, hi, hp, hl):
    t = len(doors); L = tuple(range(t)); tR = tau(n, E)
    J = max(max(lo.values()), 1)
    fams = [transversals(n, E, tR + j) for j in range(J + 1)]
    cov = {tuple(sorted(p)) for e in E for p in itertools.combinations(e, 2)}
    pairs = [p for p in itertools.combinations(range(n), 2) if p not in cov]
    pm = {p: tuple(sum(1 << k for k, T in enumerate(F) if (T >> p[0]) & 1 or (T >> p[1]) & 1) for F in fams) for p in pairs}
    groups = collections.defaultdict(list)          # pairs with equal masks are interchangeable for every bound
    for p in pairs: groups[pm[p]].append(p)
    sigs = list(groups)
    checks = {i: [U for U in subsets(L) if U and U[-1] == i] for i in L}
    def cle(U, asg, j):
        if j >= len(U): return True
        if j < 0: return False
        if j > J: return True
        m = -1
        for i in U: m &= asg[i][j]
        return m != 0
    def cval(U, asg):
        for j in range(J + 1):
            if cle(U, asg, j): return j
        return J + 1
    hits = []
    used = collections.Counter()
    def dfs(asg, idx):
        i = len(asg)
        if i == t:
            if exact_ok(doors, lambda U: cval(U, asg), hp, hl):
                it = {g: iter(groups[g]) for g in sigs}
                hits.append([next(it[g]) for g in asg])
            return len(hits) >= 1
        start = idx[-1] if i and doors[i] == doors[i - 1] else 0   # same door: unordered
        for k in range(start, len(sigs)):
            g = sigs[k]
            if used[g] >= len(groups[g]): continue
            asg.append(g); used[g] += 1; idx.append(k)
            if all(cle(U, asg, hi[U]) and not cle(U, asg, lo[U] - 1) for U in checks[i]):
                if dfs(asg, idx): return True
            asg.pop(); used[g] -= 1; idx.pop()
        return False
    dfs([], [])
    return hits


def structure_ok(n, E, doors, asg):
    """L = F - efx + N + links on 7 + n points: linear, sparse, F7-free, Q8-free."""
    edges = [tuple(e) for e in KL] + [tuple(v + 7 for v in e) for e in E] + \
            [tuple(sorted((doors[i], asg[i][0] + 7, asg[i][1] + 7))) for i in range(len(doors))]
    V = 7 + n
    seen = set()
    for e in edges:
        for p in itertools.combinations(e, 2):
            if p in seen: return 'not linear'
            seen.add(p)
    em = [sum(1 << v for v in e) for e in edges]
    for b in range(1, 1 << V):
        k = bin(b).count('1')
        if k >= 2 and sum(1 for m in em if m & b == m) > k - 2: return 'not sparse'
    for name, G, ng in (('F7', F7, 7), ('Q8', Q8, 8)):
        if has_copy(edges, V, G, ng): return 'contains ' + name
    return 'OK'


def has_copy(edges, V, G, ng):
    es = set(tuple(sorted(e)) for e in edges)
    def ext(mp):
        k = len(mp)
        if k == ng: return True
        for v in range(V):
            if v in mp: continue
            mp2 = mp + [v]
            if all(tuple(sorted(mp2[a] for a in g)) in es for g in G if max(g) == k):
                if ext(mp2): return True
        return False
    return ext([])


def main():
    cl = pickle.load(open(sys.argv[1], 'rb'))
    pieces = [(n, [tuple(e) for e in E]) for n, E in cl if n <= NMAX]
    pieces = [(n, E) for n, E in pieces if 3 * n + len(E) - 9 * tau(n, E) == S]
    print(f"s = {S}: {len(pieces)} connected classes of slack {S} with at most {NMAX} points", flush=True)
    t0 = next(t for t in range(3, 40) if (28 + S + t) % 9 == 0)
    print("t =", t0, "(t = 28 + s + t must be divisible by 9)", flush=True)
    # door multisets: every door at least once is NOT required; X doors exactly once (Lemma MX3)
    extra = t0 - 3
    cases = [tuple(sorted((1, 3, 5) + c)) for c in itertools.combinations_with_replacement((0, 2, 4, 6), extra)]
    total = 0
    for doors in cases:
        lo, hi, hp, hl = bounds(doors, S)
        if any(lo[U] > hi[U] for U in lo):
            print("doors", doors, ": bounds contradict, no search needed", flush=True); continue
        nh = 0
        for n, E in pieces:
            for asg in search(n, E, doors, lo, hi, hp, hl):
                nh += 1; total += 1
                print("HIT doors", doors, "n", n, "E", E, "pairs", asg, "->", structure_ok(n, E, doors, asg), flush=True)
                break
        print("doors", doors, ":", nh, "classes with a realisation", flush=True)
    print("total hits:", total)


if __name__ == "__main__":
    main()
