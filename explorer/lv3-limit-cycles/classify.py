"""Which 3-species Lotka-Volterra interaction patterns can oscillate?  (ledger/lv3-which-webs-cycle.md, LV3-B2)

Enumerates every sign pattern of a 3-species community (each pair: none, competition, mutualism, or predation in
either direction; every species self-limited), up to relabelling: 30 patterns. Each pattern is sorted into
  NEVER  - no periodic orbit for any magnitudes and growth rates, with the proof used:
           'balanced'  (LV3-B1: some sign flip s gives s_i s_j A_ij <= 0 off the diagonal), or
           'P-forest'  (only predation links and no loop: Volterra's Lyapunov function), or
  CAN    - some magnitudes give a limit cycle: we point to a certified weak focus (cert.py) for the pattern.
With --recert every CAN certificate is re-run through cert.py (a few minutes).

    python3 classify.py [--recert]
"""
import itertools, json, glob, subprocess, sys

EDGES = [(0, 1), (0, 2), (1, 2)]
TYPES = {'0': (0, 0), 'C': (1, 1), 'M': (-1, -1), 'P>': (-1, 1), 'P<': (1, -1)}   # (A_ij, A_ji); P>: i eats j


def matrix(ts):
    A = [[1 if i == j else 0 for j in range(3)] for i in range(3)]
    for (i, j), t in zip(EDGES, ts):
        A[i][j], A[j][i] = TYPES[t]
    return A


def canon(A):
    return min(tuple(tuple(A[p[i]][p[j]] for j in range(3)) for i in range(3))
               for p in itertools.permutations(range(3)))


def balanced(A):
    return any(all(s[i] * s[j] * A[i][j] <= 0 for i in range(3) for j in range(3) if i != j)
               for s in itertools.product([1, -1], repeat=3))


def p_forest(A):
    links = [(i, j) for i, j in EDGES if A[i][j] or A[j][i]]
    only_pred = all(A[i][j] * A[j][i] < 0 for i, j in links)
    return only_pred and len(links) <= 2          # 3 links on 3 nodes is a loop


def describe(A):
    out = []
    for i, j in EDGES:
        a, b = A[i][j], A[j][i]
        if (a, b) == (1, 1): out.append(f'{i+1},{j+1} compete')
        elif (a, b) == (-1, -1): out.append(f'{i+1},{j+1} mutualists')
        elif (a, b) == (-1, 1): out.append(f'{i+1} eats {j+1}')
        elif (a, b) == (1, -1): out.append(f'{j+1} eats {i+1}')
    return '; '.join(out) or 'no interactions'


def cert_index():
    idx = {}
    for f in sorted(glob.glob('certs/*.json') + glob.glob('certs/witness/*.json')):
        if f.endswith('_cand.json') or 'cert_output' in f:
            continue
        try:
            d = json.load(open(f))
        except Exception:
            continue
        P = d.get('pattern')
        if not P or any(P[i][i] != 1 for i in range(3)):
            continue                              # self-limited patterns only
        c = canon(P)
        if c not in idx or d['order'] < idx[c][1]:
            idx[c] = (f, d['order'])              # keep the cheapest (lowest order) certificate
    return idx


if __name__ == '__main__':
    recert = '--recert' in sys.argv
    pats = {}
    for ts in itertools.product(TYPES, repeat=3):
        A = matrix(ts)
        pats.setdefault(canon(A), A)
    idx = cert_index()
    never = can = missing = 0
    for c, A in sorted(pats.items(), key=lambda kv: (sum(1 for i, j in EDGES if kv[1][i][j] or kv[1][j][i]), kv[0])):
        nlinks = sum(1 for i, j in EDGES if A[i][j] or A[j][i])
        if balanced(A):
            verdict, why = 'NEVER', 'balanced (LV3-B1)'
        elif p_forest(A):
            verdict, why = 'NEVER', 'predation-only, no loop (Volterra)'
        else:
            verdict = 'CAN'
            if c in idx:
                why = f'certified order-{idx[c][1]} focus: {idx[c][0]}'
                if recert:
                    rad, prec = (25, 400) if idx[c][1] <= 3 else (40, 1100)
                    r = subprocess.run([sys.executable, 'cert.py', idx[c][0], '--rad', str(rad), '--prec', str(prec)],
                                       capture_output=True, text=True)
                    ok = '"certified": true' in r.stdout
                    why += '  [re-certified]' if ok else '  [RE-CERT FAILED]'
                    if not ok:
                        missing += 1
            else:
                why = 'NO CERTIFICATE'
                missing += 1
        never += verdict == 'NEVER'
        can += verdict == 'CAN'
        print(f'{verdict:5s} | {nlinks} links | {describe(A):45s} | {why}')
    print(f'\n{len(pats)} patterns: {never} never cycle, {can} can cycle, {missing} without a valid certificate')
    print('CLASSIFICATION COMPLETE' if missing == 0 else 'CLASSIFICATION INCOMPLETE')
