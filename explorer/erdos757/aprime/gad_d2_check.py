"""Data check for Lemma D2 (GAD.md §G12): in a sparsity circuit Z (c edges on c + 1 points, every proper edge subset
sparse) with exactly three points of degree 2 (the doors), a pair of doors in no common edge has a_ij >= -8, where
a_ij = 4c + 3 - 9 tau_Z(d_i, d_j); and if the doors are not collinear, max over pairs of a_ij >= -8.

Circuits are built as Z = Y + g with Y a connected member of Q with n - 2 edges (from the class list) and g a new
linear edge on Y's points such that Z is a circuit. Only the circuit structure is used, as in the lemma.
usage: python3 gad_d2_check.py classes.pkl
"""
import collections, itertools, os, pickle, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)


def tau_with(n, E, D=()):
    em = [sum(1 << v for v in e) for e in E]; dm = sum(1 << v for v in D); best = 99
    for T in range(1 << n):
        if T & dm == dm and bin(T).count('1') < best and all(T & m for m in em): best = bin(T).count('1')
    return best


def is_circuit(n, Z):
    """Z has n - 1 edges on n points and every proper non-empty edge subset F spans >= |F| + 2 points."""
    for S in range(1, 1 << n):
        pts = bin(S).count('1'); e = sum(1 for f in Z if all((S >> v) & 1 for v in f))
        if e and e < len(Z) and e > pts - 2: return False
    return True


cl = pickle.load(open(sys.argv[1], 'rb')); st = collections.Counter(); seen = set()
for n, E in cl:
    if len(E) != n - 2: continue
    pairs = {frozenset(p) for e in E for p in itertools.combinations(e, 2)}
    for g in itertools.combinations(range(n), 3):
        if any(frozenset(p) in pairs for p in itertools.combinations(g, 2)): continue
        Z = [tuple(e) for e in E] + [g]
        deg = collections.Counter(v for e in Z for v in e)
        doors = [v for v in range(n) if deg[v] == 2]
        if len(doors) != 3 or any(deg[v] < 2 for v in range(n)): continue
        if not is_circuit(n, Z): continue
        st['circuits with 3 doors'] += 1
        c = len(Z); a = {}
        for p in itertools.combinations(doors, 2):
            a[p] = 4 * c + 3 - 9 * tau_with(n, Z, p)
            adj = any(set(p) <= set(e) for e in Z)
            if not adj:
                st['non-adjacent pairs'] += 1
                if a[p] < -8: st['VIOLATION non-adjacent'] += 1; print('VIOLATION', n, Z, p, a[p])
        collinear = tuple(sorted(doors)) in {tuple(sorted(e)) for e in Z}
        key = 'collinear' if collinear else 'not collinear'
        st[key] += 1
        if not collinear and max(a.values()) < -8: st['VIOLATION max'] += 1; print('VIOLATION max', n, Z, a)
        st[f'{key}: min over pairs of a_ij = {min(a.values())}'] += 1
for k in sorted(st): print(k, st[k])
