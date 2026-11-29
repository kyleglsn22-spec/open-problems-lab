"""Self-tests for focusn.py.
(1) n = 3: agrees with the 3-species code on the order-5 point of arXiv:2611.29524.
(2) n = 4 with a decoupled, self-limited 4th species: same L's as the 3-species module
    (the centre manifold is the same), for the certified tri02 order-8 point."""
import json, os, sys
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, '..', 'lv3-limit-cycles'))
import flint
from focusn import focus_quantities, AcbRing, hopf4
import focus as f3

def load(name):
    c = json.load(open(os.path.join(here, '..', 'lv3-limit-cycles', 'certs', name)))
    return c

def main():
    R = AcbRing(400)
    c = load('wsd2611_order5.json')
    A = [[flint.acb(x) for x in r] for r in c['A']]
    L = focus_quantities(A, 5, R)
    L3 = f3.focus_quantities(A, 5, f3.ArbRing(400))
    ok1 = all(abs(float((a - b).mid())) < 1e-30 * max(1, abs(float(b.mid()))) for a, b in zip(L, L3))
    print('n=3 vs focus.py:', [a.str(8) for a in L], ok1)
    c = load('tri02_order8.json')
    A3 = [[flint.acb(x) for x in r] for r in c['A']]
    A4 = [r + [flint.acb(0)] for r in A3] + [[flint.acb(0)] * 3 + [flint.acb('0.7')]]
    L4 = focus_quantities(A4, 8, R)
    L3 = f3.focus_quantities(A3, 8, f3.ArbRing(400))
    # L_k is defined up to a positive factor (eigenvector scaling): compare vanishing and sign.
    ok2 = all(abs(float(a.mid())) < 1e-25 for a in L4[:7]) and float(L4[7].mid()) * float(L3[7].mid()) > 0
    print('n=4 decoupled vs n=3:', [a.str(6) for a in L4], 'L8 (3-species code):', L3[7].str(6), ok2)
    # (3), (4): one-way links. If species 4 feels species 1-3 but does not affect them, or affects them but does
    # not feel them (then x4 = 1 is invariant), the 4-species L's must vanish exactly like the 3-species ones.
    # These exercise the coupled centre-manifold block (h4 != 0 in case 3).
    ok3 = True
    for kind in ('feels', 'affects'):
        if kind == 'feels':
            B = [r + [flint.acb(0)] for r in A3] + [[flint.acb('-0.8'), flint.acb('0.6'), flint.acb('-1.3'), flint.acb('0.9')]]
        else:
            B = [r + [flint.acb(v)] for r, v in zip(A3, ('0.4', '-0.7', '1.1'))] + [[flint.acb(0)] * 3 + [flint.acb('0.9')]]
        LB = focus_quantities(B, 8, R)
        okk = all(abs(float(a.mid())) < 1e-25 for a in LB[:7]) and float(LB[7].mid()) * float(L3[7].mid()) > 0
        print('n=4 one-way (%s):' % kind, [a.mid().str(3, radius=False) for a in LB], okk)
        ok3 = ok3 and okk
    print('SELFTEST', 'PASS' if ok1 and ok2 and ok3 else 'FAIL')
    return ok1 and ok2 and ok3

if __name__ == '__main__':
    sys.exit(0 if main() else 1)
