"""Which "high cost needs high slack" statements does the 3-edge-cut census assumption actually use? (ATOM3B.md §1; data)

For every profile pair that survives the local lemmas (atom3_profiles.py) and is killed only by the census lookup of
atom3_phi.py, this lists the side statements that the kill uses:

    (pattern, c, delta >= d)  ==>  s(X) >= v

where X is a side, pattern the sharing pattern of its three crossing parts, c the cost vector over the 7 nonempty sets
of parts, d the delta of ATOM3.md §2 and v the slack the kill needs, which is at most the least slack the census saw
for a dominating profile (99 = the census saw none). The proven local bound L (side_lower / block_ok) is printed next
to it: the statement is a genuine gap exactly when v > L.

Then the statements are grouped into families by the shape of the parts (up to permuting the three parts) and each
family is tested against F3 ("three forced points need slack 7"): a statement implies a case of F3 when its parts are
three different single points, its c is at most the all-ones vector of three forced points, and v >= 7.

usage: python3 atom3b_needs.py CENSUS.pkl [g0] [noperm]"""
import pickle, itertools, collections, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from atom3_profiles import *

prof, minn = pickle.load(open(sys.argv[1], 'rb'))
for _a in sys.argv:   # extra=FILE.pkl: also use these profiles (e.g. disconnected sides from atom3b_disc.py)
    if _a.startswith('extra='):
        _p, _m = pickle.load(open(_a[6:], 'rb'))
        for _k, _v in _p.items():
            if _v < prof.get(_k, 99): prof[_k] = _v; minn[_k] = _m.get(_k, 0)
PERM = 'noperm' not in sys.argv   # close the census under reorderings of the parts (ATOM3B.md §2); 'noperm' = old lookup
if PERM: prof, minn = perm_close(prof, minn)
G0 = len(sys.argv) > 2 and sys.argv[2] == 'g0'
ORDER = [frozenset(c) for r in range(1, 4) for c in itertools.combinations(range(3), r)]
FULL = frozenset(range(3))
bypat = collections.defaultdict(list)
for (sizes, pat, cvec, fl, dl), s in prof.items(): bypat[(sizes, pat)].append((cvec, s, dl))
if G0:
    for _p in (((0, 1), (0, 2), (0, 3)), ((0, 1), (1, 2), (1, 3))): bypat[((2, 2, 2), _p)].append(((0, 0, 0, 1, 1, 1, 1), 4, 3))

def patkey(parts):
    lab = {}; pat = []
    for P in parts: pat.append(tuple(lab.setdefault(v, len(lab)) for v in P))
    return (tuple(len(P) for P in parts), tuple(pat))

def phi(parts, c, d):
    cv = tuple(c[S] for S in ORDER); best = 99
    for cvec, sg, dl in bypat.get(patkey(parts), []):
        if dl >= d and all(a >= b for a, b in zip(cvec, cv)): best = min(best, sg)
    return best

def dmin(parts):
    return 1 if len(set(x for p in parts for x in p)) == 1 else 2

def canon_side(parts, c):
    """canonical form of (parts, c) under permutations of the three parts and relabelling of the points."""
    best = None
    for pi in itertools.permutations(range(3)):
        P2 = [parts[pi[i]] for i in range(3)]
        for flips in itertools.product((0, 1), repeat=3):
            seq = [P[::-1] if (f and len(P) == 2) else P for P, f in zip(P2, flips)]
            lab = {}
            for P in seq:
                for v in P: lab.setdefault(v, len(lab))
            pat = tuple(tuple(sorted(lab[v] for v in P)) for P in P2)
            key = (tuple(len(P) for P in P2), pat)
            cv = tuple(c[frozenset(pi[i] for i in S)] for S in ORDER)
            cand = (key, cv)
            if best is None or cand < best: best = cand
    return best

splits = []        # every pair-split that the census lookup kills
need = {}          # (canon pattern, cvec, d) -> (v needed, L proven, census value)
joint = 0; resid = collections.Counter(); killed_local = 0; total = 0
for sizesK in itertools.product((1, 2), repeat=3):
    sizesR = tuple(3 - x for x in sizesK)
    for Kp in canon_labelings(sizesK):
        for Rp in canon_labelings(sizesR):
            if not linear(Kp, Rp): continue
            CK = cost_functions(Kp); CR = cost_functions(Rp)
            for cK, fK in CK:
                LK = side_lower(Kp, Rp, cK, fK)
                for cR, fR in CR:
                    t = min(cK[S] + cR[FULL - S] for S in SUBS)
                    if t == 0: continue
                    LR = side_lower(Rp, Kp, cR, fR)
                    ok0 = False
                    for sK in (0, max(1, LK)):
                        if sK == 0 and (LK > 0 or not block_ok(cK, fK)): continue
                        for sR in (0, max(1, LR)):
                            if sR == 0 and (LR > 0 or not block_ok(cR, fR)): continue
                            if sK + sR + 3 - 9 * t <= 0: ok0 = True
                    if not ok0: continue
                    total += 1
                    a0 = LK if (LK > 0 or block_ok(cK, fK)) else 1
                    b0 = LR if (LR > 0 or block_ok(cR, fR)) else 1
                    goal = 9 * t - 2          # s(K) + s(R) >= goal  <=>  s(H) >= 1
                    for dK in range(dmin(Kp), 6):
                        dR = max(5 - dK, dmin(Rp))
                        aC = max(a0, phi(Kp, cK, dK)); bC = max(b0, phi(Rp, cR, dR))
                        if a0 + b0 >= goal: continue
                        if aC + bC < goal: resid[(t, aC + bC + 3 - 9 * t)] += 1; continue
                        splits.append((canon_side(Kp, cK) + (dK,), a0, aC, canon_side(Rp, cR) + (dR,), b0, bC, goal, total))
                        reqs = []
                        if a0 + bC >= goal and aC + b0 >= goal:
                            # either side alone suffices: record the cheaper one in the "needed" sense (both, as options)
                            reqs = [('K', max(a0, goal - b0)), ('R', max(b0, goal - a0))]
                            opt = True
                        elif a0 + bC >= goal: reqs = [('R', max(b0, goal - a0))]; opt = False
                        elif aC + b0 >= goal: reqs = [('K', max(a0, goal - b0))]; opt = False
                        else:
                            joint += 1
                            # both needed; split the goal so that each side asks no more than its census value
                            vK = max(a0, goal - bC); vR = goal - vK
                            reqs = [('K', vK), ('R', vR)]; opt = False
                        for side, v in reqs:
                            parts, c, d, L, cen = (Kp, cK, dK, a0, aC) if side == 'K' else (Rp, cR, dR, b0, bC)
                            v = min(v, cen)
                            if v <= L: continue
                            key = canon_side(parts, c) + (d,)
                            old = need.get(key)
                            tag = 'opt' if opt else 'must'
                            if old is None or v > old[0] or (v == old[0] and old[3] == 'opt'):
                                need[key] = (v, L, cen, tag)

print('survivor pairs:', total, '| pair-splits not killed by the census:', dict(resid), '| splits needing both sides:', joint)
# drop statements implied by another one (weaker hypothesis: c pointwise <=, d <=, same pattern; at least as large v)
keys = list(need)
def implied(k, k2):
    (p, cv, d), (p2, cv2, d2) = (k[0], k[1], k[2]), (k2[0], k2[1], k2[2])
    return p == p2 and d2 <= d and all(b <= a for a, b in zip(cv, cv2)) and need[k2][0] >= need[k][0] and k2 != k
core = [k for k in keys if not any(implied(k, k2) for k2 in keys)]
print('needed side statements:', len(need), '| after removing ones implied by a weaker-hypothesis statement:', len(core))
fam = collections.defaultdict(list)
for k in core: fam[k[0]].append(k)
def f3case(k):
    """implies a case of F3: three different single points, hypothesis no stronger than three forced points, v >= 7."""
    (sizes, pat), cv, d = k[0], k[1], k[2]
    return sizes == (1, 1, 1) and len(set(pat)) == 3 and all(x <= 1 for x in cv) and need[k][0] >= 7
def ftype(k):
    """F-type: every part is forced (c = 1 on each single part) and the statement asks more than the proven bound."""
    return all(x == 1 for x in k[1][:3])
print()
print('family (sizes, pattern) | #statements | needed slack v range | proven L range | census values | #unrealised | implies an F3 case')
for p in sorted(fam, key=lambda p: -len(fam[p])):
    ks = fam[p]
    vs = [need[k][0] for k in ks]; Ls = [need[k][1] for k in ks]; cs = [need[k][2] for k in ks]
    print(p, '|', len(ks), '|', (min(vs), max(vs)), '|', (min(Ls), max(Ls)), '|', sorted(set(cs)), '|',
          sum(1 for c in cs if c == 99), '|', sum(1 for k in ks if f3case(k)), '|', sum(1 for k in ks if ftype(k)))
print()
print('all core statements: pattern, c over (0,1,2,01,02,12,012), delta >= d ==> s >= v  [proven L, census, must/opt]')
for k in sorted(core, key=lambda k: (k[0], -need[k][0], k[1], k[2])):
    v, L, cen, tag = need[k]
    print(k[0], k[1], 'd>=%d' % k[2], '==> s >= %d' % v, '[L=%d census=%s %s]' % (L, cen if cen < 99 else 'none', tag),
          'F3-CASE' if f3case(k) else ('F-type' if ftype(k) else ''))

# Ablation: assume a statement family at its census value, everything else only at the proven bound L.
def revived(assume):
    """number of survivor PAIRS (some delta split not killed) when only the statements picked by assume are used."""
    return len(set(pid for kK, a0, aC, kR, b0, bC, goal, pid in splits
               if (aC if assume(kK) else a0) + (bC if assume(kR) else b0) < goal))
print()
print('ablation over', len(set(x[-1] for x in splits)), 'survivor pairs that need the census: number revived when a family is NOT assumed')
print('  assume everything:', revived(lambda k: True))
print('  assume nothing (local bounds only):', revived(lambda k: False))
print('  drop all F-type (every part forced):', revived(lambda k: not ftype(k)))
print('  ONLY F-type assumed:', revived(lambda k: ftype(k)))
print('  drop every statement with a forced part:', revived(lambda k: not any(x == 1 for x in k[1][:3])))
for p in sorted(fam, key=lambda p: -len(fam[p])):
    print('  drop family', p, ':', revived(lambda k, p=p: k[0] != p))
