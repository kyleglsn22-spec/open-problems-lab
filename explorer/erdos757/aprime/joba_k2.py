"""Idea-seat on-call 34, check K2 (ATOM-GAP): build atoms by gluing two pieces with k = 3 or 4 crossing triples.

Side L: connected Q8-free members of C with slack <= 4 (all up to 12 points, cached list) and the 9 blocks.
Side R: connected Q8-free members up to 12 points with slack <= 8 that have forced points (in no minimum
transversal); every crossing triple meets R inside its forced points ("forced side", the profile of CUT2 and EDGE3).
Crossing triple i = part L_i (1 or 2 points of L) + part R_i (2 or 1 points of R). With R's parts forced, tau rises
by 1 over tau(L) + tau(R) exactly when no minimum transversal of L meets all k parts L_i; then the glued slack is
s(L) + s(R) + k - 9. We keep glued graphs that are linear, in Q (sparse, F7-free, Q8-free), leafless and have no
<= 2-edge cut (atoms), and report the least slack reached for each n. Per (L, R, size pattern) at most CAP
L-tuples are tried (sampled), so this is a search, not an exhaustive census.
usage: python3 joba_k2.py CLASSES_PKL [k] [CAP]
CLASSES_PKL is the list written by `python3 make_classes_pkl.py 12 classes_12.pkl` (all connected Q8-free members
of C up to 12 points, 118,969 classes; not in git, about 55 minutes). The committed log used k = 3, CAP = 5."""
import collections, itertools, pickle, random, sys, os, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from aprime_core import H as HG, has_q8, has_f7, alpha
from conjb_ext20_core import max_indep_sets
from joba_cuts import all_classes
from joba_g1 import cuts, leafless
from joba_d2 import sparse_ok


def info(n, E):
    a = alpha(n, E); M = [frozenset(range(n)) - S for S in max_indep_sets(n, E, a)]
    co = {frozenset(p) for e in E for p in itertools.combinations(e, 2)}
    parts = [(v,) for v in range(n)] + [p for p in itertools.combinations(range(n), 2) if frozenset(p) not in co]
    mask = {p: sum(1 << i for i, T in enumerate(M) if set(p) & T) for p in parts}
    forced = [v for v in range(n) if mask[(v,)] == 0]
    return dict(n=n, E=list(E), s=3 * n + len(E) - 9 * (n - a), parts=parts, mask=mask, forced=forced, co=co)


def linear(E):
    seen = {}
    for i, e in enumerate(E):
        for p in itertools.combinations(sorted(e), 2):
            if p in seen: return False
            seen[p] = i
    return True


def main():
    k = int(sys.argv[2]) if len(sys.argv) > 2 else 3; CAP = int(sys.argv[3]) if len(sys.argv) > 3 else 20
    random.seed(1)
    pool = [(n, list(E)) for n, E in pickle.load(open(sys.argv[1], 'rb'))]
    pool += [(n, list(E)) for n, E, s, q8 in all_classes() if s == 0 and n == 14 and not q8]
    infos = [info(n, E) for n, E in pool]
    Ls = [I for I in infos if I['s'] <= 4]
    Rs = [I for I in infos if I['s'] <= 8 and I['forced'] and I['n'] <= 12]
    print(f"k = {k}: {len(Ls)} L pieces, {len(Rs)} R pieces with forced points", flush=True)
    best = {}; stats = collections.Counter(); t0 = time.time()
    for R in Rs:
        F = R['forced']
        rparts = [(v,) for v in F] + [p for p in itertools.combinations(F, 2) if frozenset(p) not in R['co']]
        for L in Ls:
            if L['s'] + R['s'] + k - 9 > 2: continue
            # all R-tuples (unordered, parts may repeat a point but not a pair)
            for rt in itertools.combinations(rparts, k):
                sizes = [3 - len(p) for p in rt]
                cand = [[p for p in L['parts'] if len(p) == sz] for sz in sizes]
                tried = 0
                if any(not c for c in cand): continue
                for _ in range(CAP * 20):
                    if tried >= CAP: break
                    lt = [random.choice(c) for c in cand]
                    acc = -1
                    for p in lt: acc &= L['mask'][p]
                    if acc: continue   # some MT of L meets all parts: tau does not rise
                    tried += 1
                    nL = L['n']; n = nL + R['n']
                    E = L['E'] + [tuple(v + nL for v in e) for e in R['E']]
                    E += [tuple(sorted(list(lp) + [v + nL for v in rp])) for lp, rp in zip(lt, rt)]
                    stats['candidates'] += 1
                    if not linear(E): stats['not linear'] += 1; continue
                    if not leafless(n, E): stats['leaf'] += 1; continue
                    if not sparse_ok(n, E): stats['not sparse'] += 1; continue
                    h = HG(n)
                    for e in E: h.add(e)
                    if has_f7(h) or has_q8(h): stats['F7/Q8'] += 1; continue
                    if cuts(n, E): stats['has <=2 cut'] += 1; continue
                    s = 3 * n + len(E) - 9 * (n - alpha(n, E))
                    stats[('atom in Q', n, 's', s)] += 1
                    key = (n, s)
                    if key not in best: best[key] = (L['n'], L['s'], R['n'], R['s'], E); print("  new", key, (L['n'], L['s'], R['n'], R['s']), f"{time.time()-t0:.0f}s", flush=True)
    print("stats:"); [print("   ", kk, v) for kk, v in sorted(stats.items(), key=str)]
    print("least slack reached per n, with (|L|, s(L), |R|, s(R)) and an example:")
    for (n, s) in sorted(best):
        print("   ", (n, s), best[(n, s)][:4], best[(n, s)][4])


if __name__ == '__main__':
    main()
