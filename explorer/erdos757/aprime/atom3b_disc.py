"""Disconnected sides for the 3-edge-cut census (ATOM3B.md §6; data).

The census of atom3_census.py lists connected classes only. A side X of a 3-edge cut may be disconnected; each
component holds a crossing point (H is connected). This script builds the profiles of disconnected sides from the
profiles of their components:
- an *item* of a component is a part lying inside it, or one point of a pair part that is split between two
  components (G0 of ATOM3.md §5 is the isolated point y plus the edge x1x2x3, with three split pairs {y, x_i});
- the item census lists, for every connected class (all with <= 11 points, 12 points with slack <= SMAX, the ten
  14-point sets, and the isolated point) and every ordered choice of 1 or 2 items, the least slack per
  (sizes, pattern, cost vector, delta); 3 items come from the main census, closed under reorderings;
- for X with components X_1..X_m, slack and delta add (delta capped at 5), and the cost of meeting a set S of parts is
  the least, over the choice of a witness point for each split pair, of the sum of the component costs.
Only Pareto-minimal component profiles are combined (higher costs, higher delta, lower slack), which loses nothing for
the dominance lookup of atom3_phi.py.

usage: python3 atom3b_disc.py CLASSES.pkl CENSUS.pkl SMAX OUT.pkl
OUT.pkl has the format of the census (key (sizes, pattern, cvec, (), delta) -> least slack, and minimal n) and holds
the disconnected profiles only; atom3_phi.py and atom3b_needs.py accept it through the option extra=OUT.pkl."""
import pickle, itertools, collections, sys, os
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, '..', 'slack'))
from atom3_profiles import canon_labelings, perm_close
import blocks

def trans(n, em, k): return [sum(1 << v for v in T) for T in itertools.combinations(range(n), k) if all(sum(1 << v for v in T) & m for m in em)]
def subs(k): return [c for r in range(1, k + 1) for c in itertools.combinations(range(k), r)]
def patkey(items):
    lab = {}; pat = []
    for P in items: pat.append(tuple(lab.setdefault(v, len(lab)) for v in P))
    return (tuple(len(P) for P in items), tuple(pat))

def item_census(classes, smax):
    out = {}          # (k, sizes, pattern, cvec, delta) -> least slack (k = 1, 2)
    items = []
    for n, E in classes:
        em = [sum(1 << v for v in e) for e in E]
        k = 0
        while not trans(n, em, k): k += 1
        s = 3 * n + len(E) - 9 * k
        if s <= smax or n <= 11: items.append((n, E, k, s))
    for name, A in blocks.BLOCKS.items():
        A = sorted(A); idx = {x: i for i, x in enumerate(A)}
        items.append((14, [tuple(sorted(idx[x] for x in e)) for e in blocks.aps(A)], 6, 0))
    items.append((1, [], 0, 3))           # the isolated point
    for n, E, k, s in items:
        em = [sum(1 << v for v in e) for e in E]
        fams = [trans(n, em, k + j) for j in range(3)]
        cov = {p for e in E for p in itertools.combinations(sorted(e), 2)}
        cands = [(v,) for v in range(n)] + [p for p in itertools.combinations(range(n), 2) if p not in cov]
        mask = {P: [sum(1 << i for i, T in enumerate(F) if any(T >> v & 1 for v in P)) for F in fams] for P in cands}
        best = [bin(b).count('1') - sum(1 for m in em if m & b == m) for b in range(1 << n)]
        for bit in range(n):
            for b in range(1 << n):
                if not b >> bit & 1 and best[b | 1 << bit] < best[b]: best[b] = best[b | 1 << bit]
        for r in (1, 2):
            for tup in itertools.permutations(cands, r):
                cv = []
                for S in subs(r):
                    for j in range(3):
                        m = -1
                        for i in S: m &= mask[tup[i]][j]
                        if m: break
                    else: j = 3
                    cv.append(j)
                pm = sum(1 << v for v in set(x for P in tup for x in P))
                d = min(best[pm], 5)
                key = (r,) + patkey(tup) + (tuple(cv), d)
                if s < out.get(key, 99): out[key] = s
    return out

def pareto(entries):
    """entries: list of (cvec, delta, s); keep those not dominated (another with cvec >=, delta >=, s <=)."""
    entries = sorted(set(entries), key=lambda e: e[2])
    keep = []
    for cv, d, s in entries:
        if any(all(a >= b for a, b in zip(cv2, cv)) and d2 >= d and s2 <= s for cv2, d2, s2 in keep): continue
        keep.append((cv, d, s))
    return keep

def set_partitions(lst):
    if not lst: yield []; return
    first, rest = lst[0], lst[1:]
    for p in set_partitions(rest):
        for i in range(len(p)): yield p[:i] + [[first] + p[i]] + p[i + 1:]
        yield [[first]] + p

if __name__ == '__main__':
    classes = pickle.load(open(sys.argv[1], 'rb'))
    prof, minn = pickle.load(open(sys.argv[2], 'rb'))
    prof, minn = perm_close(prof, minn)
    SMAX = int(sys.argv[3])
    ic = item_census(classes, SMAX)
    print(len(ic), 'one- and two-item profiles', flush=True)
    by = collections.defaultdict(list)
    for (r, sizes, pat, cv, d), s in ic.items(): by[(sizes, pat)].append((cv, d, s))
    for (sizes, pat, cv, fl, d), s in prof.items(): by[(sizes, pat)].append((cv, d, s))
    by = {k: pareto(v) for k, v in by.items()}
    ORDER = [c for r in range(1, 4) for c in itertools.combinations(range(3), r)]
    out = {}
    for sizes in itertools.product((1, 2), repeat=3):
        for parts in canon_labelings(sizes):
            pts = sorted(set(x for P in parts for x in P))
            for part in set_partitions(pts):
                if len(part) < 2: continue
                comp = {x: j for j, B in enumerate(part) for x in B}
                # items per component, in the order of the parts; a split pair gives a point item to each side
                citems = [[] for _ in part]; where = []   # where[i] = list of (component, item index) witnesses of part i
                for P in parts:
                    js = sorted(set(comp[x] for x in P)); w = []
                    if len(js) == 1:
                        j = js[0]
                        if tuple(P) not in citems[j]: citems[j].append(tuple(P))
                        w.append((j, citems[j].index(tuple(P))))
                    else:
                        for x in P:
                            j = comp[x]
                            if (x,) not in citems[j]: citems[j].append((x,))
                            w.append((j, citems[j].index((x,))))
                    where.append(w)
                if any(len(it) > 3 for it in citems): continue
                lists = []
                for it in citems:
                    lists.append(by.get(patkey(it), []))
                if any(not L for L in lists): continue
                ksubs = [{S: i for i, S in enumerate(subs(len(it)))} for it in citems]
                for combo in itertools.product(*lists):
                    s = sum(e[2] for e in combo); d = min(5, sum(e[1] for e in combo))
                    cv = []
                    for S in ORDER:
                        bestc = 99
                        for choice in itertools.product(*[where[i] for i in S]):
                            need = collections.defaultdict(set)
                            for j, t in choice: need[j].add(t)
                            tot = 0
                            for j, T in need.items():
                                tot += combo[j][0][ksubs[j][tuple(sorted(T))]]
                            bestc = min(bestc, tot)
                        cv.append(min(bestc, 3))
                    key = (sizes, patkey(parts)[1], tuple(cv), (), d)
                    if s < out.get(key, 99): out[key] = s
    print(len(out), 'disconnected side profiles', flush=True)
    pickle.dump((out, {k: 0 for k in out}), open(sys.argv[4], 'wb'))
