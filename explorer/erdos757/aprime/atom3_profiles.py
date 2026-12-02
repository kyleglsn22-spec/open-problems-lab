"""3-edge cuts in a smallest T* counterexample: profile enumeration (ATOM3.md; data and bookkeeping, not a proof).

H = K u R with exactly three crossing edges h1, h2, h3. Each crossing edge meets K in a part (1 or 2 points) and R in
the complementary part. For a side X and a set S of crossing edges, c_X(S) = least extra cost (over tau(X)) of a
transversal of X meeting the X-parts of S. Then tau(H) = tau(K) + tau(R) + t with t = min_S c_K(S) + c_R(S^c), and
s(H) = s(K) + s(R) + 3 - 9t. A profile (parts with their sharing pattern, c, forced flags) survives if s(H) <= 0 is
compatible with the lower bounds on s(K), s(R) coded in side_lower and block_ok (T* below n, F3 below n, FD, Lemma 9,
Theorem 10, representative deletion, partial sub-webs X + some crossing edges with new pendant points).
Run as a script: prints the number of surviving profiles by s(H)."""
import itertools, collections, sys
SUBS = [frozenset(c) for r in range(4) for c in itertools.combinations(range(3), r)]

def canon_labelings(sizes):
    """assign labels to slots: part i has sizes[i] slots; labels canonical (first-use order)."""
    slots = [(i, j) for i in range(3) for j in range(sizes[i])]
    out = []
    def rec(k, lab, nxt):
        if k == len(slots):
            parts = [[] for _ in range(3)]
            for (i, j), l in zip(slots, lab): parts[i].append(l)
            if all(len(set(p)) == len(p) for p in parts): out.append([tuple(sorted(p)) for p in parts])
            return
        for l in range(nxt + 1):
            rec(k + 1, lab + [l], max(nxt, l + 1) if l == nxt else nxt)
    rec(0, [], 0)
    return out

def linear(Kp, Rp):
    edges = [set(('K', x) for x in Kp[i]) | set(('R', x) for x in Rp[i]) for i in range(3)]
    return all(len(edges[a] & edges[b]) <= 1 for a, b in itertools.combinations(range(3), 2))

def hitnum(parts, S):
    """least number of points meeting every part in S (points = labels)."""
    S = list(S)
    if not S: return 0
    pts = sorted(set(x for i in S for x in parts[i]))
    for k in range(1, 4):
        for T in itertools.combinations(pts, k):
            if all(set(parts[i]) & set(T) for i in S): return k
    return 3

def cost_functions(parts):
    """monotone c on SUBS, c(empty)=0, unit steps, c(S) <= hitnum; with forced flags per point consistent with singles."""
    pts = sorted(set(x for p in parts for x in p))
    res = []
    order = sorted(SUBS, key=len)
    def rec(k, c):
        if k == len(order):
            res.append(dict(c)); return
        S = order[k]
        if not S: c[S] = 0; rec(k + 1, c); return
        lo = max(c[S - {i}] for i in S); hi = min(min(c[S - {i}] for i in S) + 1, hitnum(parts, S))
        for v in range(lo, hi + 1):
            c[S] = v; rec(k + 1, c)
        del c[S]
    rec(0, {})
    out = []
    for c in res:
        for fl in itertools.product((0, 1), repeat=len(pts)):
            f = dict(zip(pts, fl))
            ok = True
            for i in range(3):
                need = int(all(f[x] for x in parts[i]))
                if c[frozenset([i])] != need: ok = False; break
            # a forced point p: any set S whose parts all contain... (skip) ; a point in a part with c=0 single could still be forced
            # implied parts: if part j contains a part i of S, adding j costs nothing
            for S in SUBS:
                for j in range(3):
                    if j in S: continue
                    if any(set(parts[i]) <= set(parts[j]) for i in S) and c[S | {j}] != c[S]: ok = False
            if ok: out.append((c, f))
    return out

F3 = True   # assume F3 below n (STRUCTURE.md: the atom statement is conditional on F3)
def forced_cost(f):
    k = sum(f.values())
    return 0 if k == 0 else (3 if k == 1 else (6 if k == 2 or not F3 else 7))

def side_lower(parts, other, c, f):
    """lower bound on the slack of side X:
    - forced points (FD / Lemma 9 / Theorem 10): 1 -> 3, >= 2 -> 6;
    - deletion of representatives A (one point per part of S): X - A is smaller, slack >= 0, so
      9 c(S) <= s + 6|A| - e(A), and e(A) >= ceil(|A|/3) (crossing points have X-degree >= 1, assumed);
    - sub-webs G_Q = X + {h_i : i in Q} with the other side's parts of Q as new points (T*: >= 1 with a leaf)."""
    L = forced_cost(f)
    for S in SUBS:
        if not S: continue
        for A in itertools.product(*[parts[i] for i in S]):
            a = len(set(A))
            L = max(L, 9 * c[S] - 6 * a + -(-a // 3))
    for Q in SUBS:
        if not Q: continue
        sub = [other[i] if i in Q else () for i in range(3)]
        pts = sorted(set(x for i in Q for x in other[i])); r = len(pts)
        d = min(c[S] + hitnum(sub, Q - S) for S in SUBS if S <= Q)
        cnt = collections.Counter(x for i in Q for x in other[i])
        leaf = any(v == 1 for v in cnt.values())
        L = max(L, 9 * d - 3 * r - len(Q) + (1 if leaf else 0))
    return L

def block_ok(c, f):
    # s = 0: union of blocks: no forced points, any <= 2 parts co-optimal (Fact P / different blocks)
    return sum(f.values()) == 0 and all(c[S] == 0 for S in SUBS if len(S) <= 2) and c[frozenset(range(3))] <= 1


if __name__ == "__main__":
    surv = collections.Counter()
    for sizesK in itertools.product((1, 2), repeat=3):
        sizesR = tuple(3 - x for x in sizesK)
        for Kp in canon_labelings(sizesK):
            for Rp in canon_labelings(sizesR):
                if not linear(Kp, Rp): continue
                CK = cost_functions(Kp); CR = cost_functions(Rp)
                for cK, fK in CK:
                    LK = side_lower(Kp, Rp, cK, fK)
                    for cR, fR in CR:
                        t = min(cK[S] + cR[frozenset(range(3)) - S] for S in SUBS)
                        if t == 0: continue
                        LR = side_lower(Rp, Kp, cR, fR)
                        best = None
                        for sK in (0, max(1, LK)):
                            if sK == 0 and (LK > 0 or not block_ok(cK, fK)): continue
                            for sR in (0, max(1, LR)):
                                if sR == 0 and (LR > 0 or not block_ok(cR, fR)): continue
                                v = sK + sR + 3 - 9 * t
                                best = v if best is None else min(best, v)
                        if best is not None and best <= 0: surv[best] += 1
    print("surviving profiles by least s(H):", dict(sorted(surv.items())), "total", sum(surv.values()))


def perm_close(prof, minn=None):
    """Close a census dict {(sizes, pattern, cvec, flags, delta): least slack} under the 6 orders of the three parts
    and the order of the two points inside each pair part.
    atom3_census.py lists each unordered triple of parts once, in one order (single points before pairs), but a cut
    may meet a side's parts in any order. Without this closure the lookup misses every reordering, for example every
    side whose parts have sizes (2, 2, 1) (ATOM3B.md §2)."""
    subs = [c for r in range(1, 4) for c in itertools.combinations(range(3), r)]
    out = dict(prof); outn = dict(minn) if minn is not None else None
    for (sizes, pat, cvec, fl, kap), s in prof.items():
        cmap = dict(zip(subs, cvec))
        for pi, flips in itertools.product(itertools.permutations(range(3)), itertools.product((0, 1), repeat=3)):
            if any(f and len(pat[pi[i]]) == 1 for i, f in enumerate(flips)): continue
            # new part i = old part pi[i], with its two points swapped when flips[i] (the census stores a pair in
            # vertex order, so its labels can come out as (1, 0); the cut's patterns have sorted pairs)
            P2 = [pat[pi[i]][::-1] if flips[i] else pat[pi[i]] for i in range(3)]
            lab = {}; npat = []
            for P in P2: npat.append(tuple(lab.setdefault(v, len(lab)) for v in P))
            ncv = tuple(cmap[tuple(sorted(pi[i] for i in S))] for S in subs)
            inv = {new: old for old, new in lab.items()}
            nfl = tuple(fl[inv[j]] for j in range(len(lab))) if fl else ()
            key = (tuple(len(P) for P in P2), tuple(npat), ncv, nfl, kap)
            if s < out.get(key, 99):
                out[key] = s
                if outn is not None: outn[key] = minn[(sizes, pat, cvec, fl, kap)]
            elif outn is not None and s == out[key] and minn[(sizes, pat, cvec, fl, kap)] < outn.get(key, 99):
                outn[key] = minn[(sizes, pat, cvec, fl, kap)]
    return out, outn
