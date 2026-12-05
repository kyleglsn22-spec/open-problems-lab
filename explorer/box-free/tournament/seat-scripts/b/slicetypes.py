# Slice-type bookkeeping for a box-free 20-cube in which EVERY slot (all three directions) has >= 95 ones (H95).
# Side type = multiset of nonzero line imbalances rho (entries in -2..2, all pair sums in [-2,2]).
from itertools import product
from fractions import Fraction as Fr
def sides():
    out = []
    for two in (0, 1):
        for mtwo in (0, 1):
            for p in range(0, 8):
                for m in range(0, 8):
                    if two and p: continue
                    if mtwo and m: continue
                    if two + mtwo + p + m > 20: continue
                    vec = [2] * two + [-2] * mtwo + [1] * p + [-1] * m
                    vec += [0] * (20 - len(vec))
                    n1 = n2 = 0; ok = True
                    for i in range(20):
                        for j in range(i):
                            d = abs(vec[i] + vec[j])
                            if d > 2: ok = False
                            n1 += d == 1; n2 += d == 2
                    if not ok: continue
                    s = sum(v * v for v in vec); h = n1 + 2 * n2
                    if h > 100: continue
                    out.append(dict(name=(two, mtwo, p, m), s=s, delta=sum(vec), n1=n1, n2=n2, h=h))
    return out
S = sides()
print(len(S), "side types with h<=100")
slices = []   # (energy, specials, delta, names)
for a in S:
    for b in S:
        if a['delta'] != b['delta'] or abs(a['delta']) > 1: continue
        ua2 = 100 - b['s'] - a['h']; ub2 = 100 - a['s'] - b['h']
        if ua2 < 0 or ub2 < 0 or ua2 % 2 or ub2 % 2: continue
        ua, ub = ua2 // 2, ub2 // 2
        Delta = (2 * b['s'] + a['n1']) - (2 * a['s'] + b['n1'])   # = (8b+4c)_a - (8b+4c)_b
        if Delta % 4: continue
        ex = abs(Delta) // 4
        if Delta > 0 and ex > ua: continue
        if Delta < 0 and ex > ub: continue
        sp = a['n2'] + b['n2'] + ex
        slices.append((a['s'] + b['s'], sp, a['delta'], a['name'], b['name'], a['s'], b['s']))
print(len(slices), "feasible (side,side') slice types under (star)+Frobenius")
ev = [t for t in slices if t[2] == 0]; od = [t for t in slices if t[2] != 0]
def pareto(L):
    best = {}
    for t in L:
        if t[0] not in best or t[1] < best[t[0]][1]: best[t[0]] = t
    return [best[k] for k in sorted(best)]
print("even slices (energy s+s', min specials, sides):")
for t in pareto(ev): print("  ", t)
print("odd slices:")
for t in pareto(od): print("  ", t)
# aggregated LP: 60 slices, <=6 odd; need sum energy >= 600 ; sum(specials) + energy/2 <= 1440.
# minimise sum(sp + en/2) subject to energy >= 600: LP optimum uses <=2 even types and <=2 odd types (few constraints); brute force.
pe, po = pareto(ev), pareto(od)
best = None
for n_odd in range(0, 7):
    for o in po + [None]:
        if (o is None) != (n_odd == 0): continue
        eo = n_odd * (o[0] if o else 0); co = n_odd * (o[1] + Fr(o[0], 2) if o else 0)
        ne = 60 - n_odd; need = 600 - eo
        for A in pe:
            for B in pe:
                if A[0] >= B[0] and A is not B: continue
                # fraction f of B
                if A is B:
                    if A[0] * ne < need: continue
                    cost = ne * (A[1] + Fr(A[0], 2))
                else:
                    if B[0] * ne < need: continue
                    f = max(Fr(0), Fr(need - A[0] * ne, (B[0] - A[0]) * ne))
                    cost = ne * ((1 - f) * (A[1] + Fr(A[0], 2)) + f * (B[1] + Fr(B[0], 2)))
                tot = cost + co
                if best is None or tot < best[0]: best = (tot, n_odd, o, A, B)
print("min total (specials + E/2) needing 600 energy:", float(best[0]), "budget 1440;", best[1:])
for n_odd in (0,):
    b2 = None
    for A in pe:
        for B in pe:
            if A[0] >= B[0] or B[0] * 60 < 600: continue
            f = max(Fr(0), Fr(600 - A[0] * 60, (B[0] - A[0]) * 60))
            cost = 60 * ((1 - f) * (A[1] + Fr(A[0], 2)) + f * (B[1] + Fr(B[0], 2)))
            if b2 is None or cost < b2[0]: b2 = (cost, A, B)
    print("with no odd slices:", float(b2[0]), b2[1:])
# dual certificate: every even slice type has sp >= 8*en - 60 ; odd ones sp >= 8*en - 60 - 14
worst_e = min(t[1] - 8 * t[0] + 60 for t in ev); worst_o = min(t[1] - 8 * t[0] + 60 for t in od)
print("min over even types of sp-8en+60 =", worst_e, "; over odd types =", worst_o)
# then: sum sp >= 8*EN - 3600 - 14K, sum sp <= 1440 - EN/2, EN >= 600 + 36K  => contradiction iff 8.5*(600+36K) > 5040+14K
print([8.5 * (600 + 36 * K) - (5040 + 14 * K) for K in range(7)])
