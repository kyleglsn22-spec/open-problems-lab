"""Independent check of focus2.py: real-coordinate Lyapunov-function recursion in exact
rational arithmetic (sympy), at a random rational parameter point.
V = x^2 + y^2 + sum V_m (homogeneous degree m), dV/dt = sum eta_k (x^2+y^2)^(k+1)."""
import sympy as sp, random
from fractions import Fraction as Fr
from focus2 import focus_quantities

x, y = sp.symbols('x y')
import pickle, sys
import json
p = [sp.Rational(q) for q in (json.load(open(sys.argv[1])) if sys.argv[1].endswith('.json') else pickle.load(open(sys.argv[1], 'rb')))]
p = [sp.Rational(str(sp.Float(q, 45))) for q in p]
a1, a2, a3, a4, a5, b3, b4, b5 = p
b1 = -(1 + a1**2) / a2
u, v = sp.symbols('u v')
P = a1*u + a2*v + a3*u**2 + a4*u*v + a5*v**2
Q = b1*u - a1*v + b3*u**2 + b4*u*v + b5*v**2
up, vp = (1+u)*P, (1+v)*Q
# real change: (u,v) = T (s,t), T = [[1, a1],[0, b1]]
s, t = x, y
sub = {u: s + a1*t, v: b1*t}
upp, vpp = sp.expand(up.subs(sub, simultaneous=True)), sp.expand(vp.subs(sub, simultaneous=True))
sdot = sp.expand(upp - a1/b1*vpp)
tdot = sp.expand(vpp/b1)
assert sp.Poly(sdot, x, y).coeff_monomial(y) == -1 and sp.Poly(tdot, x, y).coeff_monomial(x) == 1
N = int(sys.argv[2])
V = x**2 + y**2
etas = []
for m in range(3, 2*N + 3):
    cs = sp.symbols(f'c0:{m+1}')
    Vm = sum(cs[i]*x**(m-i)*y**i for i in range(m+1))
    W = V + Vm
    dW = sp.expand(sp.diff(W, x)*sdot + sp.diff(W, y)*tdot)
    dWm = sp.Poly(dW, x, y)
    eqs = [dWm.coeff_monomial(x**(m-i)*y**i) for i in range(m+1)]
    if m % 2 == 0:
        eta = sp.Symbol('eta')
        target = sp.Poly(sp.expand(eta*(x**2+y**2)**(m//2)), x, y)
        eqs = [e - target.coeff_monomial(x**(m-i)*y**i) for i, e in enumerate(eqs)]
        sol = sp.solve(eqs, list(cs) + [eta], dict=True)[0]
        etas.append(sol[eta])
    else:
        sol = sp.solve(eqs, list(cs), dict=True)[0]
    Vm = Vm.subs(sol).subs({c: 0 for c in cs})
    V = sp.expand(V + Vm)
print("real recursion eta:", [sp.N(e, 10) for e in etas])
import mpmath as mp
mp.mp.dps = 60
L = focus_quantities([mp.mpf(sp.Rational(q).p)/sp.Rational(q).q for q in p], N, I=mp.mpc(0,1), conj=mp.conj, re=mp.re)
print("focus2 L:", [mp.nstr(q,10) for q in L])
print("ratios:", [float(etas[i])/L[i] for i in range(N)])
