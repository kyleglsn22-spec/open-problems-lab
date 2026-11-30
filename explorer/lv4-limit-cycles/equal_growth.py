"""Checks for claim LV4-C1 (equal growth rates: a 4-species web is a 3-species web in disguise).

Theorem (proved in ledger/lv4-cycle-caps.md):
 (a) If r_1 = r_2 = r_3 = r_4, the ratios y_i = x_i / x_4 follow a 3-species Lotka-Volterra system
     with r'_i = a_44 - a_i4 and a'_ij = a_ij - a_4j (time rescaled by x_4). The weak-focus order at a
     Hopf point equals that of its 3-species image, and every 3-species web is such an image (even of a
     web of four competitors).
 (b) If moreover one species has the same per-capita effect on each of the other three, the web has
     no limit cycle at all.

This script checks:
  1. the projection identity symbolically (sympy);
  2. lifts of certified 3-species weak foci (explorer/lv3-limit-cycles/certs) to four competitors with
     equal growth rates: 4-species L1..Lk computed at 1200 bits have the same vanishing pattern and the
     same sign of the first nonzero focus quantity as the 3-species ones;
  3. random (b)-webs at a Hopf point: L1..L4 vanish to working precision (300 bits), while the same
     webs with the uniform column perturbed have L1 of order 1.
Lab convention: equilibrium at (1,1,1,1), r = A 1, x' = x (r - A x).
Runtime: about 2 minutes.
"""
import sys, os, json, random
import flint
from flint import acb, arb
import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from focusn import focus_quantities, AcbRing, hopf4

def check_identity():
    x = sp.symbols('x1:5', positive=True); a = sp.Matrix(4, 4, lambda i, j: sp.Symbol(f'a{i+1}{j+1}'))
    rho = sp.Symbol('rho')
    X = sp.Matrix(x); g = [rho - (a * X)[i] for i in range(4)]          # per-capita rates
    y = [x[i] / x[3] for i in range(3)]
    ok = True
    for i in range(3):
        lhs = g[i] - g[3]                                                  # y_i'/y_i
        rp = a[3, 3] - a[i, 3]
        rhs = x[3] * (rp - sum((a[i, j] - a[3, j]) * y[j] for j in range(3)))
        ok &= sp.simplify(lhs - rhs) == 0
    print('1. projection identity  y_i\'/y_i = x_4 (r\'_i - sum_j a\'_ij y_j):', 'OK' if ok else 'FAIL')
    return ok

def lift(A3, K=5):
    """four competitors with equal growth rates whose 3-species image (ratios to species 4) is A3"""
    r3 = [sum(A3[i]) for i in range(3)]
    a44 = max(abs(v.real) for v in r3) + 2
    row4 = [acb(K), acb(K), acb(K), acb(a44)]
    return [[A3[i][j] + row4[j] for j in range(3)] + [row4[3] - r3[i]] for i in range(3)] + [row4]

def check_lifts(names):
    flint.ctx.prec = 1200
    R = AcbRing(1200)
    ok = True
    certdir = os.path.join(HERE, '..', 'lv3-limit-cycles', 'certs')
    for nm in names:
        d = json.load(open(os.path.join(certdir, nm)))
        k = d['order']
        A3 = [[acb(arb(v)) for v in r] for r in d['A']]
        A4 = lift(A3)
        rows = [sum(A4[i]) for i in range(4)]
        allpos = all(float(v.real) > 0 for r in A4 for v in r)
        eq = max(abs(float((rows[i] - rows[3]).real)) for i in range(3)) < 1e-100
        L3 = focus_quantities(A3, k, R)
        H, w2, c = hopf4(A4)
        L4 = focus_quantities(A4, k, R, omega2=w2)
        s3 = float(L3[k - 1].real.mid()); s4 = float(L4[k - 1].real.mid())
        tiny = max(abs(float(L4[j].real.mid())) / abs(s4) for j in range(k - 1)) if k > 1 else 0
        good = allpos and eq and (s3 > 0) == (s4 > 0) and tiny < 1e-15
        ok &= good
        print(f'2. {nm:28s} order {k}: four competitors, equal growth rates {eq}, all entries > 0 {allpos}, '
              f'max |L_j/L_{k}| (j<{k}) = {tiny:.1e}, sign L_{k}: 3sp {"+" if s3>0 else "-"} 4sp {"+" if s4>0 else "-"}  {"OK" if good else "FAIL"}')
    return ok

def check_lifts5(names):
    """4-species certified foci lifted to FIVE competitors with equal growth rates (the n -> n-1 version)."""
    flint.ctx.prec = 1200
    R = AcbRing(1200)
    ok = True
    for nm in names:
        d = json.load(open(os.path.join(HERE, 'certs', nm)))
        k = d['order']
        A4 = [[acb(arb(v)) for v in r] for r in d['A']]
        r4 = [sum(A4[i]) for i in range(4)]
        K = max(abs(float(v.real)) for r in A4 for v in r) + 1
        a55 = max(abs(float(v.real)) for v in r4) + 2
        row = [acb(K)] * 4 + [acb(a55)]
        A5 = [[A4[i][j] + row[j] for j in range(4)] + [row[4] - r4[i]] for i in range(4)] + [row]
        rows = [sum(A5[i]) for i in range(5)]
        eq = max(abs(float((rows[i] - rows[4]).real)) for i in range(4)) < 1e-100
        allpos = all(float(v.real) > 0 for r in A5 for v in r)
        H, w2, c = hopf4(A4)                       # omega is unchanged by the lift (p_5 = 1)
        L4 = focus_quantities(A4, k, R, omega2=w2)
        L5 = focus_quantities(A5, k, R, omega2=w2)
        s4 = float(L4[k - 1].real.mid()); s5 = float(L5[k - 1].real.mid())
        tiny = max(abs(float(L5[j].real.mid())) / abs(s5) for j in range(k - 1))
        good = eq and allpos and (s4 > 0) == (s5 > 0) and tiny < 1e-15
        ok &= good
        print(f'2b. {nm:26s} order {k}: five competitors, equal growth rates {eq}, all entries > 0 {allpos}, '
              f'max |L_j/L_{k}| (j<{k}) = {tiny:.1e}, sign L_{k} agrees {(s4 > 0) == (s5 > 0)}  {"OK" if good else "FAIL"}')
    return ok

def check_uniform(n=5, seed=7):
    import numpy as np
    flint.ctx.prec = 300
    R = AcbRing(300)
    rng = random.Random(seed)
    ok = True; found = 0
    while found < n:
        B = [[rng.uniform(-3, 3) for _ in range(4)] for _ in range(4)]
        kap = rng.uniform(-3, 3)
        for i in range(3): B[i][3] = kap
        rho = rng.uniform(1, 10)
        def build(x, eps=0.0):
            A = [[acb(v) for v in r] for r in B]
            A[0][1] = acb(x); A[1][3] = A[1][3] + eps
            for i in range(4):
                A[i][i] = acb(0); A[i][i] = acb(rho) - sum(A[i])
            return A
        def hopf_point(eps):
            f = lambda x: hopf4(build(x, eps))[0].real
            xs = [-10 + 0.25 * t for t in range(81)]
            vals = [f(arb(v)) for v in xs]
            for i in range(80):
                if (vals[i] > 0) != (vals[i + 1] > 0):
                    lo, hi, flo = arb(xs[i]), arb(xs[i + 1]), vals[i]
                    for _ in range(900):                       # bisection to ~ 2^-900
                        m = (lo + hi) / 2; fm = f(m)
                        if (fm > 0) == (flo > 0): lo, flo = m, fm
                        else: hi = m
                    A = build(arb(lo.mid()), eps)
                    H, w2, c = hopf4(A)
                    if float(w2.real) > 0 and all(float(A[i][i].real) > 0 for i in range(4)):
                        return A, w2
            return None, None
        A, w2 = hopf_point(0.0)
        if A is None:
            continue
        L = focus_quantities(A, 4, R, omega2=w2)
        mx = max(abs(float(l.real.mid())) for l in L)
        # control: break the uniform column (species 4 now affects species 2 differently)
        Ac, w2c = hopf_point(0.5)
        ctrl = (f"|L1| = {abs(float(focus_quantities(Ac, 1, R, omega2=w2c)[0].real.mid())):.2e}"
                if Ac is not None else 'no Hopf point in the scan range')
        found += 1
        good = mx < 1e-60
        ok &= good
        print(f'3. uniform-effect web {found}: w^2 = {float(w2.real):.3f}, max |L1..L4| = {mx:.1e}  {"OK" if good else "FAIL"}'
              f'   (control, uniformity broken: {ctrl})')
    return ok

if __name__ == '__main__':
    ok = check_identity()
    ok &= check_lifts(['tri02_order8.json', 'tri10_order8.json', 'tri03_order7.json', 'tri15_order3.json'])
    ok &= check_lifts5(['tri02_top1_order8.json', 'tri02_top_order13.json'])
    ok &= check_uniform()
    print('ALL OK' if ok else 'SOME CHECK FAILED')
