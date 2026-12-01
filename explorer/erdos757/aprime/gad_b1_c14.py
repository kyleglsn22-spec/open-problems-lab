"""(B1) at hull size c = 14 (GAD.md §G14): the one profile left by gad_b1_acct.py with C1 relaxed to a(d) >= -4
needs a(d) = -4 at every door, i.e. Z - d is a 14-point block for every door d (Lemma C1, equality case). Here Z is
a circuit with 15 points and 14 edges, three doors of degree 2 and all other points of degree 3. So Z is a block B
plus a point d with two disjoint edges into B (all pairs are tried; the degree filter then keeps only Z with three
doors of degree 2 and every other point of degree 3). This script lists all
such Z over the ten blocks and checks: Z is a circuit, Z has the right degrees, Z - d' is a block for every door
d', and the hull profile a(D) = 4c + 3 - 9 tau_Z(D) that the survivor needs (a0 = 5, a_i = a_ij = -4, a_123 = -13).
usage: python3 gad_b1_c14.py
"""
import itertools, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, '..', 'slack'))
from blocks import BLOCKS, aps


def tau_with(n, E, D=()):
    em = [sum(1 << v for v in e) for e in E]; dm = sum(1 << v for v in D); best = 99
    for T in range(1 << n):
        c = bin(T).count('1')
        if c < best and T & dm == dm and all(T & m for m in em): best = c
    return best


def is_circuit(n, Z):
    for S in range(1, 1 << n):
        pts = bin(S).count('1'); e = sum(1 for f in Z if all((S >> v) & 1 for v in f))
        if e and e < len(Z) and e > pts - 2: return False
    return e == len(Z) and len(Z) == n - 1


def is_block(n, E):
    pts = sorted(set(v for e in E for v in e))
    if len(pts) != 14 or len(E) != 12: return False
    rl = {v: i for i, v in enumerate(pts)}
    return tau_with(14, [tuple(rl[x] for x in e) for e in E]) == 6


cands = circuits = full = match = 0
for name, A in BLOCKS.items():
    idx = {a: i for i, a in enumerate(sorted(A))}
    E = [tuple(idx[x] for x in e) for e in aps(A)]
    covered = {frozenset(p) for e in E for p in itertools.combinations(e, 2)}
    deg = [sum(1 for e in E if v in e) for v in range(14)]
    free = [p for p in itertools.combinations(range(14), 2) if frozenset(p) not in covered]
    for p, q in itertools.combinations(free, 2):
            if set(p) & set(q): continue
            Z = E + [p + (14,), q + (14,)]
            cands += 1
            dg = [sum(1 for e in Z if t in e) for t in range(15)]
            doors = [t for t in range(15) if dg[t] == 2]
            if len(doors) != 3 or any(dg[t] not in (2, 3) for t in range(15)): continue
            if not is_circuit(15, Z): continue
            circuits += 1
            if not all(is_block(15, [e for e in Z if dd not in e]) for dd in doors): continue
            full += 1
            a = {D: 4 * 14 + 3 - 9 * tau_with(15, Z, D) for r in range(4) for D in itertools.combinations(doors, r)}
            need = all(a[(dd,)] == -4 for dd in doors) and all(a[P] == -4 for P in itertools.combinations(doors, 2))
            print(name, "Z =", Z, "doors", doors, "a =", a, "matches survivor:", need, flush=True)
            match += need
print(f"candidates {cands}, circuits with right degrees {circuits}, Z - d a block at every door {full}, "
      f"matching the survivor's a-profile {match}")
