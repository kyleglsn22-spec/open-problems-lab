"""Turn a search record (theta) into a certificate candidate (decimal-string matrix)."""
import sys, json, itertools
import mpmath
from patterns import PATTERNS
mpmath.mp.dps = 80

def theta_to_A(theta, s):
    fe = [(i, j) for i in range(3) for j in range(3) if s[i][j] != 0 and (i, j) != (0, 0)]
    A = [[mpmath.mpf(s[i][j]) for j in range(3)] for i in range(3)]
    for t, (i, j) in enumerate(fe):
        A[i][j] = s[i][j] * mpmath.exp(mpmath.mpf(theta[t]))
    return A

if __name__ == '__main__':
    pat, order, theta_json, out = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4]
    s = PATTERNS[pat]['A']
    theta = json.loads(theta_json)
    A = theta_to_A(theta, s)
    # unknowns: off-diagonal entries first, then diagonal
    cand = [e for e in [(0,1),(0,2),(1,0),(1,2),(2,0),(2,1),(1,1),(2,2)] if s[e[0]][e[1]] != 0]
    json.dump({'pattern': s, 'A': [[mpmath.nstr(x, 70) for x in r] for r in A], 'order': order,
               'unknowns': [list(u) for u in cand[:order]], 'theta': theta}, open(out, 'w'))
