"""The four double cores left by conjb_mixed_cores.py (DOORS.md section 12): for each, the F7/Q8 copies through efx
inside K, the sparsity circuits inside K, the set I of points lying in all of them (with K-degrees), and every way to
add a THIRD copy through efx that uses a new edge, keeping every efx point of K-degree <= 3 (Lemma XD) and
K - efx linear, sparse, F7-free and Q8-free.
Finally, the degree-4 kill is checked on EVERY labelled 10-point union (not only one representative per class):
some point of K-degree >= 4 lies in every copy through efx and every sparsity violation inside K.
usage: python3 conjb_mixed_four.py   (about 2 min; reads results/conjb_mixed_cores.log)
"""
import contextlib, io, itertools, os, sys, collections
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from aprime_core import H, has_f7, has_q8
with contextlib.redirect_stdout(io.StringIO()):
    from conjb_mixed_cores import sparse, linear, wl, T, surv_labelled
import re
cores = []
for line in open(os.path.join(HERE, 'results', 'conjb_mixed_cores.log')):
    if 'degree on efx = 3' in line:
        n = int(re.search(r'n=(\d+)', line).group(1)); efx = eval(re.search(r'efx=(\([^)]*\))', line).group(1))
        U = eval(line[line.index('['):])
        cores.append((n, U, efx))
def copies(n, E, pat, k):
    Es = set(E); out = set()
    def rec(img):
        if len(img) == k:
            out.add(frozenset(tuple(sorted(img[v] for v in f)) for f in pat)); return
        i = len(img)
        for w in range(n):
            if w in img: continue
            img2 = img + [w]
            if all(tuple(sorted(img2[v] for v in f)) in Es for f in pat if max(f) <= i): rec(img2)
    rec([]); return out
def analyse(n, U, efx):
    obs = list(copies(n, U, *T['F7']) | copies(n, U, *T['Q8']))
    obs = [o for o in obs if tuple(efx) in o]
    viol = []
    for r in range(1, len(U) + 1):
        for F in itertools.combinations(U, r):
            V = set(v for f in F for v in f)
            if len(F) > len(V) - 2 and not any(set(g) <= set(F) for g in viol): viol.append(F)
    I = set(range(n))
    for o in obs: I &= set(v for f in o for v in f)
    for F in viol: I &= set(v for f in F for v in f)
    deg = collections.Counter(v for f in U for v in f)
    return len(obs), len(viol), sorted(I), {v: deg[v] for v in sorted(I)}
for n, U, efx in cores:
    print('CORE', n, len(U), efx, analyse(n, U, efx))
    # extend by a third copy through efx
    found = {}
    S1 = set(U); old = [v for v in range(n) if v not in efx]
    for t2, (E2, n2) in T.items():
        for g in E2:
            rest = [v for v in range(n2) if v not in g]
            for perm in itertools.permutations(efx):
                def rec(i, mp, nxt):
                    if i == len(rest): yield dict(mp), nxt; return
                    v = rest[i]
                    for w in old:
                        if w in mp.values(): continue
                        mp[v] = w; yield from rec(i + 1, mp, nxt); del mp[v]
                    mp[v] = nxt; yield from rec(i + 1, mp, nxt + 1); del mp[v]
                for mp, nn in rec(0, dict(zip(g, perm)), n):
                    E2m = {tuple(sorted(mp[v] for v in f)) for f in E2}
                    if E2m <= S1: continue
                    U2 = sorted(S1 | E2m)
                    dg = collections.Counter(v for f in U2 for v in f)
                    if max(dg[v] for v in efx) > 3 or not linear(U2): continue
                    Lm = [f for f in U2 if f != tuple(efx)]
                    h = H(nn)
                    for f in Lm: h.add(f)
                    if has_f7(h) or has_q8(h) or not sparse(nn, Lm): continue
                    found.setdefault(wl(nn, U2), (nn, U2))
    print('   third copies (new edges):', len(found))
    for nn, U2 in found.values(): print('   EXT', nn, len(U2), U2, analyse(nn, U2, efx))

ok = bad = 0
for n, U, efx in sorted(surv_labelled):
    if n != 10: continue
    _, _, I, degI = analyse(n, list(U), efx)
    if any(d >= 4 for d in degI.values()): ok += 1
    else: bad += 1; print('   NO DEGREE-4 POINT IN ALL OBSTRUCTIONS:', n, U, efx)
print('labelled 10-point unions: %d with a point of K-degree >= 4 in every obstruction, %d without' % (ok, bad))
