"""'Prime' oscillating 5-species Lotka-Volterra webs (ledger/lv4-limit-cycles.md, LV4-P3).

Local ('Hopf') version of LV4-P1: a web is Hopf-prime if some magnitudes give a Hopf point with L1 != 0 (a limit
cycle born at the coexistence point), while no 3- or 4-species sub-web and no web with one link fewer has a Hopf point.
Known Hopf-free webs: provably calm ones (primes4.never), the three positive-loop squares (primes4 --prove),
and disconnected webs whose parts are Hopf-free (block-diagonal Jacobian).

Steps: backtracking enumeration of all 5-species sign patterns whose ten 3-species sub-webs are provably calm, whose
4-species sub-webs contain no negative-loop square (the LV4-P1 primes), that are connected and not provably calm;
then re-certify the Hopf point of each with cert5.py (certs/primes5/) and test link-minimality against that list.

    python3 primes5.py        # about 5 minutes (enumeration) + 1 minute (certificates)
"""
import itertools, json, glob, os, sys
import primes4 as P
from cert5 import certify
HERE = os.path.dirname(os.path.abspath(__file__))
N = 5
E = list(itertools.combinations(range(N), 2))
T = list(P.TYPES.values())
eidx = {e: k for k, e in enumerate(E)}
done_at = {}
for S in itertools.combinations(range(N), 3):
    done_at.setdefault(max(eidx[(S[0], S[1])], eidx[(S[0], S[2])], eidx[(S[1], S[2])]), []).append(S)


def square_sign(B):
    adj = {i: [j for j in range(4) if j != i and B[i][j]] for i in range(4)}
    cyc = [0, adj[0][0]]
    while len(cyc) < 4:
        cyc.append([j for j in adj[cyc[-1]] if j not in cyc][0])
    f = 1
    for k in range(4):
        f *= B[cyc[k]][cyc[(k + 1) % 4]]
    return f


def enumerate5():
    res = {}
    A = [[1 if i == j else 0 for j in range(N)] for i in range(N)]
    def rec(k):
        if k == len(E):
            if P.never(A) or len(P.components(N, P.links(A))[0]) > 1:
                return
            for S in itertools.combinations(range(N), 4):
                B = P.sub(A, S)
                if not P.never(B) and square_sign(B) < 0:      # contains an LV4-P1 prime
                    return
            res.setdefault(P.canon(A), [r[:] for r in A])
            return
        i, j = E[k]
        for a, b in T:
            A[i][j], A[j][i] = a, b
            if all(P.never(P.sub(A, S)) for S in done_at.get(k, [])):
                rec(k + 1)
        A[i][j] = A[j][i] = 0
    rec(0)
    return res


if __name__ == '__main__':
    cands = enumerate5()
    print(f'{len(cands)} connected 5-species webs: all 3-species sub-webs calm, no negative-loop square inside, not provably calm')
    certs = {}
    for f in sorted(glob.glob(os.path.join(HERE, 'certs', 'primes5', 'web*.json'))):
        c = json.load(open(f))
        r = certify(c, 300, 30)
        certs[P.canon(c['pattern'])] = (os.path.relpath(f, HERE), r)
    hopf = {k for k, (_, r) in certs.items() if r['certified']}
    nprime = 0
    for c, A in sorted(cands.items(), key=lambda kv: (len(P.links(kv[1])), P.desc(kv[1]))):
        L = P.links(A)
        deg = tuple(sorted(sum(1 for e in L if v in e) for v in range(N)))
        shape = {(2, 2, 2, 2, 2): 'pentagon', (1, 2, 2, 2, 3): 'square + tail', (2, 2, 2, 3, 3): 'K(2,3)'}.get(deg, str(deg))
        if c not in certs:
            print(f'  {shape:13s} | NO CERTIFICATE | {P.desc(A)}'); continue
        f, r = certs[c]
        drop = []
        for (i, j) in L:
            B = [row[:] for row in A]; B[i][j] = B[j][i] = 0
            if P.canon(B) in hopf:
                drop.append(f'{i+1}-{j+1}')
        prime = r['certified'] and not drop
        nprime += prime
        print(f'  {shape:13s} | {"Hopf certified, L1 = " + r["L1"] if r["certified"] else "CERT FAILED"} | '
              f'{"PRIME" if prime else "not link-minimal (drop " + ",".join(drop) + ")"} | {P.desc(A)} | {f}')
    print(f'{nprime} Hopf-prime 5-species webs (up to relabelling)')
