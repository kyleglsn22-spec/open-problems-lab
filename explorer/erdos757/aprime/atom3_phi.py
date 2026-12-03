"""Survivors of atom3_profiles.py against the census: a side profile is assumed to need at least the least slack of a
census class whose profile dominates it (c_G >= c, delta_G >= delta), and sparsity of H needs delta_K + delta_R >= 5.
usage: python3 atom3_phi.py CENSUS.pkl UNSEEN [g0] [noperm]   (g0: also count the disconnected gadget G0 of ATOM3.md §5;
noperm: old lookup without reorderings of the parts, which misses profiles, ATOM3B.md §2)"""
import pickle, itertools, collections
import sys, os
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
UNSEEN = int(sys.argv[2])   # slack assumed for a profile no census class realises (0 = no assumption)
# phi() returns min(UNSEEN, least census slack): with UNSEEN > 0 a census class of higher slack is also capped at UNSEEN
# (conservative).
ORDER = [frozenset(c) for r in range(1,4) for c in itertools.combinations(range(3), r)]
bypat = collections.defaultdict(list)
for (sizes, pat, cvec, fl, dl), s in prof.items(): bypat[(sizes, pat)].append((cvec, s, dl))
if len(sys.argv) > 3 and sys.argv[3] == 'g0':   # G0 = isolated hub y + edge x1x2x3: star profile, slack 4, delta 3
    for _p in (((0, 1), (0, 2), (0, 3)), ((0, 1), (1, 2), (1, 3))): bypat[((2, 2, 2), _p)].append(((0, 0, 0, 1, 1, 1, 1), 4, 3))
def patkey(parts):
    lab = {}; pat = []
    for P in parts: pat.append(tuple(lab.setdefault(v, len(lab)) for v in P))
    return (tuple(len(P) for P in parts), tuple(pat))
def phi(parts, c, d):
    cv = tuple(c[S] for S in ORDER); best = UNSEEN
    for cvec, sg, dl in bypat.get(patkey(parts), []):
        if dl >= d and all(a >= b for a, b in zip(cvec, cv)): best = min(best, sg)
    return best
def dmin(parts):
    return 1 if len(set(x for p in parts for x in p)) == 1 else 2
stat = collections.Counter(); ex = []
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
                    ok0 = False
                    for sK in (0, max(1, LK)):
                        if sK == 0 and (LK > 0 or not block_ok(cK, fK)): continue
                        for sR in (0, max(1, LR)):
                            if sR == 0 and (LR > 0 or not block_ok(cR, fR)): continue
                            if sK + sR + 3 - 9 * t <= 0: ok0 = True
                    if not ok0: continue
                    stat['survivor'] += 1
                    best = None
                    for dK in range(dmin(Kp), 6):
                        dR = max(5 - dK, dmin(Rp))
                        a = max(LK, phi(Kp, cK, dK)); b = max(LR, phi(Rp, cR, dR))
                        if a == 0 and not block_ok(cK, fK): a = 1   # slack 0 only for unions of blocks
                        if b == 0 and not block_ok(cR, fR): b = 1
                        v = a + b + 3 - 9 * t
                        best = v if best is None else min(best, v)
                    if best <= 0:
                        stat[('consistent, s(H) =', best)] += 1
                        ex.append((tuple(Kp), tuple(Rp), t, best))
print(dict(stat))
for e, v in collections.Counter(ex).most_common(12): print(v, e)
print('distinct (K parts, R parts) shapes among survivors:', len(set((e[0], e[1]) for e in ex)))
