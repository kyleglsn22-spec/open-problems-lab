"""Boundary heteroclinic cycle of a competitive 3-species LV system (Zeeman class 27, May-Leonard type).

For x_i' = -x_i sum_j A_ij (x_j - 1) with growth rates r = A.1, the axial equilibria are e_i = (r_i/A_ii) e_i.
A heteroclinic cycle on the boundary of the carrying simplex exists when every species beats exactly one other
cyclically (at each e_i exactly one other species can invade). Its stability within the simplex is
nu = prod_i (contraction_i / expansion_i); nu > 1 attracting, nu < 1 repelling.

Why it matters: on the carrying simplex the flow is planar, so between the interior focus (after unfolding a weak
focus of order k into k small cycles) and the boundary cycle, Poincare-Bendixson forces extra cycles whenever the
stabilities do not match. With L_k < 0 and nu > 1 (or L_k > 0 and nu < 1) there is at least one more, large cycle.

usage: python3 hetero.py cert.json [more.json ...]     or     python3 hetero.py --log pattern logfile.jsonl
"""
import sys, json, mpmath
mpmath.mp.dps = 50

def nu_of(A):
    r = [sum(row) for row in A]
    if any(A[i][i] <= 0 or r[i] <= 0 for i in range(3)):
        return None, 'no axial equilibria'
    beats = {}
    nu = mpmath.mpf(1)
    for i in range(3):
        xi = r[i] / A[i][i]
        inv = {j: r[j] - A[j][i] * xi for j in range(3) if j != i}
        pos = [j for j in inv if inv[j] > 0]; neg = [j for j in inv if inv[j] < 0]
        if len(pos) != 1 or len(neg) != 1:
            return None, 'axial %d: %d invaders' % (i, len(pos))
        beats[pos[0]] = i      # pos[0] invades e_i, so pos[0] beats i
        nu *= -inv[neg[0]] / inv[pos[0]]
    # cyclic: every species beats exactly one other
    if sorted(beats.keys()) != [0, 1, 2] or sorted(beats.values()) != [0, 1, 2]:
        return None, 'not cyclic'
    return nu, 'heteroclinic cycle'

if __name__ == '__main__':
    args = sys.argv[1:]
    if args and args[0] == '--log':
        sys.path.insert(0, '.')
        from search import build, PATTERNS
        P = args[1]; s = PATTERNS[P]['A']
        for f in args[2:]:
            for line in open(f):
                rec = json.loads(line)
                if not rec.get('theta'): continue
                A = build([mpmath.mpf(t) for t in rec['theta']], s)
                nu, why = nu_of(A)
                print(f, rec['start'], 'order', rec['order'], 'Lk', rec['Lk'], 'nu', mpmath.nstr(nu, 12) if nu else why)
    else:
        for f in args:
            d = json.load(open(f)); A = [[mpmath.mpf(x) for x in r] for r in d['A']]
            nu, why = nu_of(A)
            print(f, 'nu =', mpmath.nstr(nu, 15) if nu else why)
