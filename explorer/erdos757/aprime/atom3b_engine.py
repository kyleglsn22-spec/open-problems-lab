"""Deletion/pendant engine for the forced-kind side statements of ATOM3B.md §1 (ATOM3B.md §5; bookkeeping, every rule is
a hand lemma, see the notes). For a side X of a 3-edge cut with crossing parts (points or pairs) and lower bounds c on the
costs of meeting sets of parts, it searches for a lower bound on s(X) by combining

  DEL(S)   S a set of parts with c(S) >= |S|, D one point per part (distinct): tau(X - D) = tau(X) and
           s(X) = s(X - D) + 3|D| + e(D), e(D) = edges at D; in X - D the remaining parts T (disjoint from D) cost
           c'(T) >= c(S u T) - |S|.                                  (FD applied |D| times; idea seat's rule DEL)
  PEND(P)  P a pair part with c(P) >= 1 (both points forced, not co-edged): X + {z} u P has tau + 1, slack s - 5, a
           leaf z, and c1(T) >= min(c(T), c(T u P) - 1).              (Lemma 9's construction; rule PEND)
  PEND2    two single parts p, q, both forced: either co-edged (Lemma 14: s >= 7) or the pendant edge pqz as in
           PEND with the merged part "p or q".                       (Lemma 9 / Lemma 14)
  BASE     slack >= 1 with a leaf (T*), forced points: 1 -> 3, 2 -> 6 (Lemmas 9, 14), >= 3 -> 7 (Theorem 10, F3,
           Lemma 8); representative deletion 9 c(S) - 6|A| + e(A).

Degrees: at the start each crossing point on one crossing edge has X-degree >= 1 (H has no leaf), so e(D) >= ceil(|D|/3)
for such points; after a move nothing is assumed (e >= 0). Sizes: X has at most n - 3 points (the other side holds an
edge), Lemmas 9 and 14 need T* up to n(Y) + 1, so the net number of added points is kept <= 1.

usage: python3 atom3b_engine.py NEEDS.log   (reads the statements of atom3b_needs.py and prints the engine bound)"""
import itertools, sys, re, functools

def subsets(idx):
    idx = sorted(idx)
    return [frozenset(c) for r in range(1, len(idx) + 1) for c in itertools.combinations(idx, r)]

class State:
    def __init__(self, parts, c, leaf, net, top, deg1):
        self.parts = parts        # dict index -> tuple of points
        self.c = c                # dict frozenset(indices) -> lower bound
        self.leaf = leaf; self.net = net; self.top = top
        self.deg1 = deg1          # points known to have degree >= 1 (top level only)
    def key(self):
        return (tuple(sorted(self.parts.items())), tuple(sorted((tuple(sorted(k)), v) for k, v in self.c.items())),
                self.leaf, self.net, self.top)

def cget(st, S):
    return st.c.get(frozenset(S), 0) if S else 0

def base(st):
    b = 1 if st.leaf else 0
    forced = set()
    for i, P in st.parts.items():
        if cget(st, [i]) >= 1: forced |= set(P)
    k = len(forced)
    b = max(b, 0 if k == 0 else 3 if k == 1 else 6 if k == 2 else 7)
    for S in subsets(st.parts):
        for A in itertools.product(*[st.parts[i] for i in S]):
            if len(set(A)) != len(A): continue
            e = -(-sum(1 for x in A if x in st.deg1) // 3) if st.top else 0
            b = max(b, 9 * cget(st, S) - 6 * len(A) + e)
    return b

@functools.lru_cache(maxsize=None)
def _bound(key):
    parts = dict(key[0]); c = {frozenset(k): v for k, v in key[1]}
    st = State(parts, c, key[2], key[3], key[4], DEG1 if key[4] else frozenset())
    return bound(st)

DEG1 = frozenset()
CODEL = 'codel' in sys.argv
TRACE = {}

def bound(st, depth=0):
    best = base(st); how = 'base'
    if depth > 5: return best
    idx = list(st.parts)
    # DEL
    for S in subsets(idx):
        if cget(st, S) < len(S): continue
        for D in itertools.product(*[st.parts[i] for i in S]):
            if len(set(D)) != len(D): continue
            e = -(-sum(1 for x in D if x in st.deg1) // 3) if st.top else 0
            gain = 3 * len(D) + e
            rest = [j for j in idx if j not in S and not (set(st.parts[j]) & set(D))]
            nc = {}
            for T in subsets(rest):
                v = cget(st, S | T) - len(S)
                if v > 0: nc[T] = v
            new = State({j: st.parts[j] for j in rest}, nc, st.leaf, st.net, False, frozenset())
            v = gain + (_bound(new.key()) if rest or new.leaf else base(new))
            if v > best: best = v; how = ('DEL', tuple(sorted(S)), D)
    # CODEL: delete one point p of a part i with c(i) = 0 that lies in a minimum transversal (for a pair part, the bound
    # is the least over its two points): tau(X - p) = tau(X) - 1, s(X) = s(X - p) - 6 + d(p), and for parts T avoiding p
    # c'(T) = c(T u {p}) >= c(T u {i}) (a transversal of X - p plus p meets T and i, and back).
    if CODEL:
        for i in idx:
            if cget(st, [i]) != 0: continue
            vals = []
            for p in st.parts[i]:
                e = (1 if p in st.deg1 else 0) if st.top else 0
                rest = [j for j in idx if j != i and p not in st.parts[j]]
                nc = {}
                for T in subsets(rest):
                    v = cget(st, T | {i})
                    if v > 0: nc[T] = v
                new = State({j: st.parts[j] for j in rest}, nc, st.leaf, st.net, False, frozenset())
                vals.append(-6 + e + (_bound(new.key()) if rest or new.leaf else base(new)))
            v = min(vals)
            if v > best: best = v; how = ('CODEL', i)
    # PEND on a pair part
    if st.net + 1 <= 1:
        for i in idx:
            P = st.parts[i]
            if len(P) != 2 or cget(st, [i]) < 1: continue
            rest = [j for j in idx if j != i]
            nc = {}
            for T in subsets(rest):
                v = min(cget(st, T), cget(st, T | {i}) - 1)
                if v > 0: nc[T] = v
            new = State({j: st.parts[j] for j in rest}, nc, True, st.net + 1, False, frozenset())
            v = 5 + _bound(new.key())
            if v > best: best = v; how = ('PEND', i)
        # PEND2 on two forced single parts
        for i, j in itertools.combinations(idx, 2):
            P, Q = st.parts[i], st.parts[j]
            if len(P) != 1 or len(Q) != 1 or P == Q or cget(st, [i]) < 1 or cget(st, [j]) < 1: continue
            rest = [k for k in idx if k not in (i, j)]
            m = max(st.parts) + 1
            nc = {}
            for T in subsets(rest):
                cT = min(cget(st, T | {i}), cget(st, T | {j}))
                v = min(cget(st, T), cT - 1)
                if v > 0: nc[T] = v
            new = State({k: st.parts[k] for k in rest}, nc, True, st.net + 1, False, frozenset())
            v = min(7, 5 + _bound(new.key()))
            if v > best: best = v; how = ('PEND2', i, j)
    TRACE[st.key()] = how
    return best

ORDER = [frozenset(c) for r in range(1, 4) for c in itertools.combinations(range(3), r)]

def gadget_bound(pattern, cvec, d, census_min):
    """Swap the other side for a small gadget G glued by the three crossing edges (idea seat: STAR = GAD §G8's R++, and
    TRI). X + G is in Q under the stated conditions, smaller than H when the other side has more than g points, and
    tau(X + G) = tau(X) + Delta with Delta = min over sets J of parts met by X of c(J) + cost of the rest of G.
    T* gives s(X + G) >= 1 unless X + G is a 14-point block; then X has 14 - g <= 11 points, which the census rules out
    when its least slack for this profile exceeds the value. Returns list of (name, bound, g)."""
    c = {frozenset(): 0}; c.update({S: v for S, v in zip(ORDER, cvec)})
    out = []
    pts = [P for P in pattern]
    def delta(costG):
        return min(c[frozenset(J)] + costG(frozenset(J)) for r in range(4) for J in itertools.combinations(range(3), r))
    # STAR: new y, k1, k2, k3; edges k1k2k3 and {k_i, y, a_i}; three distinct single points, abc not an edge (delta >= 3)
    if all(len(P) == 1 for P in pts) and len(set(pts)) == 3 and d >= 3:
        def costS(J):
            if len(J) == 3: return 1
            return min(2, 3 - len(J))      # with y: y + one k; without y: the k's of unmet a_i, at least one
        D = delta(costS); w = 3 * 4 + 4
        b = 9 * D - w
        out.append(('STAR', b + (1 if census_min > b else 0), 4))
    # TRI: new k1, k2, k3; edges k1k2k3 and {k_i} u P_i; three disjoint pairs; sparse iff delta >= 3
    if all(len(P) == 2 for P in pts) and len(set(x for P in pts for x in P)) == 6 and d >= 3:
        def costT(J): return max(3 - len(J), 1)
        D = delta(costT); w = 3 * 3 + 4
        b = 9 * D - w
        out.append(('TRI', b + (1 if census_min > b else 0), 3))
    return out

def side_bound(pattern, cvec):
    """pattern: three tuples of point labels; cvec over ORDER."""
    global DEG1
    cnt = {}
    for P in pattern:
        for x in P: cnt[x] = cnt.get(x, 0) + 1
    DEG1 = frozenset(x for x, k in cnt.items() if k == 1)
    _bound.cache_clear()
    st = State({i: tuple(P) for i, P in enumerate(pattern)}, {S: v for S, v in zip(ORDER, cvec) if v > 0}, False, 0, True, DEG1)
    return bound(st), TRACE.get(st.key())

if __name__ == '__main__':
    pat = re.compile(r'^(\(\(.*\)\)\)) (\([\d, ]+\)) d>=(\d) ==> s >= (\d+) \[L=(\d+) census=(\w+) (\w+)\]')
    tot = closed = 0; rows = []
    for line in open(sys.argv[1]):
        m = pat.match(line.strip())
        if not m: continue
        pattern = eval(m.group(1))[1]; cvec = eval(m.group(2)); v = int(m.group(4)); L = int(m.group(5))
        b, how = side_bound(pattern, cvec)
        cen = m.group(6); cmin = 99 if cen == 'none' else int(cen)
        for name, gb, g in gadget_bound(pattern, cvec, int(m.group(3)), cmin):
            if gb > b: b, how = gb, (name, 'if the other side has more than %d points' % g)
        if CODEL and cmin >= 1 and b < 1:
            # T*: a side with slack <= 0 is a block or made of blocks, and every block is in the census (all part choices)
            b, how = 1, 'T* + blocks in census'
        tot += 1; ok = max(b, L) >= v; closed += ok
        rows.append((ok, line.strip(), b, how))
    for ok, line, b, how in rows:
        print('CLOSED' if ok else 'open  ', '| engine bound %d |' % b, how, '|', line)
    print('statements:', tot, '| closed by the engine (bound >= v, or proven L >= v):', closed)
