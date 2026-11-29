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
    print('SELFTEST', 'PASS' if ok1 and ok2 else 'FAIL')
    return ok1 and ok2

if __name__ == '__main__':
    sys.exit(0 if main() else 1)
