#!/usr/bin/env python3
"""Auditor's independent checker for claim NCI-4 (Wilhelm's lattice over PG(2,61), 238,331 elements).

Written from the Lean sources (Lab/NCI/PG/Plane.lean, Lab/NCI/PG/Count.lean), not from explorer/nci/pg.py.
Reads the list `Dl` and the templates `tmpls` straight out of the Lean files, then checks:

  1. `Dl` has 62 distinct residues < 3783 and is a perfect difference set mod 3783.
  2. With m(l) = l + Dl[0..11], every point is marked by exactly 12 lines (and lies on each of them);
     PG(2,61) incidence facts (62 points per line, 62 lines per point, 1 line per pair of points).
  3. The pair set used for the level-2 elements has 61 = 62 - 1 elements; lattice size 238,331.
  4. Moment identities on random disjoint A, B in the real plane (sanity check of the Lean lemmas).
  5. Each template in `tmpls` satisfies rhs(x,y) <= lhs(x,y) for all x + y <= 62, with Count.lean's definitions.
  6. For every b <= a <= 145 with a + b >= 146 some template has budget(a,b) < total(a,b).
  7. Brute force for small primes q (3 and 5 by default, 7 with --more): the cyclic PG(2,q)
     version of the lattice (w marked points with C(w,2) >= q, drop pairs (0,j), j <= C(w,2) - q) is a lattice,
     mu(atom) = -1, mu(cc) = 1, mu(bb) = 0, and every element except top is a meet of atoms.

Stdlib only. Run: python3 -I audit/nci_pg_check.py [--more]
"""
import itertools
import os
import random
import re
import sys
from math import comb

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PLANE = os.path.join(ROOT, "Lab", "NCI", "PG", "Plane.lean")
COUNT = os.path.join(ROOT, "Lab", "NCI", "PG", "Count.lean")

N = 3783
Q = 61
W = 12
FAIL = []


def check(cond, msg):
    print(("ok   " if cond else "FAIL ") + msg)
    if not cond:
        FAIL.append(msg)


def read_Dl():
    src = open(PLANE).read()
    m = re.search(r"def Dl : List ℕ := \[([^\]]*)\]", src)
    return [int(t) for t in m.group(1).split(",")]


def read_tmpls():
    src = open(COUNT).read()
    m = re.search(r"def tmpls : List Tmpl := \[(.*?)\]\s*\n", src, re.S)
    out = []
    for tup in re.findall(r"⟨([^⟩]*)⟩", m.group(1)):
        v = [int(t) for t in tup.split(",")]
        assert len(v) == 9
        out.append(v)  # z1 z2 z3 u0 u1 u2 u3 u4 u5
    return out


def is_perfect_difference_set(D, n):
    seen = [0] * n
    for a in D:
        for b in D:
            if a != b:
                seen[(a - b) % n] += 1
    return seen[0] == 0 and all(c == 1 for c in seen[1:])


# ---- 1, 2: the plane and the marking ------------------------------------------------------------------
Dl = read_Dl()
check(len(Dl) == 62 and len(set(Dl)) == 62 and all(0 <= d < N for d in Dl), "Dl: 62 distinct residues < 3783")
check(N == Q * Q + Q + 1, "3783 = 61^2 + 61 + 1")
check(is_perfect_difference_set(Dl, N), "Dl is a perfect difference set mod 3783")

Dset = set(Dl)
marked_count = [0] * N
for l in range(N):
    pts = {(l + Dl[i]) % N for i in range(W)}
    assert len(pts) == W
    for p in pts:
        assert (p - l) % N in Dset  # marked point lies on l
        marked_count[p] += 1
check(all(c == W for c in marked_count), "every point marked by exactly 12 lines (each marked point on its line)")

# lines through a pair: sample-free full check via differences (each nonzero difference once) is item 1;
# also verify one random pair directly
rng = random.Random(20261128)
for _ in range(200):
    p, q = rng.sample(range(N), 2)
    lines = [l for l in range(N) if (p - l) % N in Dset and (q - l) % N in Dset]
    if len(lines) != 1:
        check(False, "two points on exactly one line (random sample)")
        break
else:
    check(True, "two points on exactly one line (200 random pairs, direct search)")

# ---- 3: pairs and lattice size -------------------------------------------------------------------------
pairs = [(i, j) for i in range(W) for j in range(W) if i < j and not (i == 0 and j <= 5)]
check(len(pairs) == 61 == (Q + 1) - 1, "61 pairs = line size - 1 (so mu(bb) = 1 - 62 + 61 = 0)")
size = 1 + N + N * len(pairs) + N + 1
check(size == 238331, f"lattice size {size} = 238,331")

# ---- 4: moment identities on random disjoint sets -----------------------------------------------------
lines_of = [[(l + d) % N for d in Dl] for l in range(N)]
ok = True
for trial in range(5):
    pts = rng.sample(range(N), rng.randint(20, 400))
    cut = rng.randint(0, len(pts))
    A, B = set(pts[:cut]), set(pts[cut:])
    xs = [sum(1 for p in L if p in A) for L in lines_of]
    ys = [sum(1 for p in L if p in B) for L in lines_of]
    a, b = len(A), len(B)
    ok &= sum(xs) == 62 * a and sum(ys) == 62 * b
    ok &= sum(x * (x - 1) for x in xs) == a * (a - 1) and sum(y * (y - 1) for y in ys) == b * (b - 1)
    ok &= sum(x * y for x, y in zip(xs, ys)) == a * b
    ok &= all(x + y <= 62 for x, y in zip(xs, ys))
check(ok, "moment identities sum x = 62a, sum x(x-1) = a(a-1), sum xy = ab on random disjoint A, B")

# ---- 5, 6: templates -----------------------------------------------------------------------------------
T = read_tmpls()
check(len(T) == 4, "four templates read from Count.lean")


def ind(c):
    return 1 if c else 0


def lhs(t, x, y):
    z1, z2, z3 = t[0:3]
    f = ind(x >= 2) + ind(y >= 2) + ind(x == 1 and y == 1)
    return z1 * ind(x >= 2) + z2 * ind(y >= 2) + z3 * f


def rhs(t, x, y):
    u0, u1, u2, u3, u4, u5 = t[3:9]
    return u0 + u1 * x + u2 * x * (x - 1) + u3 * y + u4 * y * (y - 1) + u5 * x * y


def total(t, a, b):
    u0, u1, u2, u3, u4, u5 = t[3:9]
    return N * u0 + 62 * u1 * a + u2 * a * (a - 1) + 62 * u3 * b + u4 * b * (b - 1) + u5 * a * b


def budget(t, a, b):
    z1, z2, z3 = t[0:3]
    return 12 * ((z1 + z3) * a + (z2 + z3) * b)


check(all(z >= 0 for t in T for z in t[0:3]), "template z's are naturals")
for k, t in enumerate(T):
    good = all(rhs(t, x, y) <= lhs(t, x, y) for x in range(63) for y in range(63) if x + y <= 62)
    check(good, f"template {k} holds on all x + y <= 62")

# own derivation of the summed inequality: sum_l rhs = total, sum_l lhs <= budget (see audit notes)
pairs_ab = [(a, b) for a in range(146) for b in range(a + 1) if a + b >= 146]
check(len(pairs_ab) == 5329, f"{len(pairs_ab)} size pairs (README says 5,329)")
bad = [(a, b) for a, b in pairs_ab if not any(budget(t, a, b) < total(t, a, b) for t in T)]
check(not bad, f"every size pair excluded by some template (unexcluded: {bad[:5]})")
use = [0] * len(T)
for a, b in pairs_ab:
    for k, t in enumerate(T):
        if budget(t, a, b) < total(t, a, b):
            use[k] += 1
print("     pairs excluded per template:", use)
# k = 146 is the smallest threshold that lets the root (3783 points) be reached; also confirm k=146 is
# what the crossing lemma is called with (sanity only)
check("PTree.crossing 146" in open(COUNT).read(), "Count.lean calls the crossing lemma with k = 146")


# ---- 7: brute-force small cyclic PG(2,q) lattices ------------------------------------------------------
def find_pds(q):
    n = q * q + q + 1
    k = q + 1
    for rest in itertools.combinations(range(2, n), k - 2):
        D = (0, 1) + rest
        if is_perfect_difference_set(D, n):
            return list(D)
    return None


def brute(q):
    n = q * q + q + 1
    D = find_pds(q)
    assert D is not None
    w = next(w for w in range(2, q + 2) if comb(w, 2) >= q)
    drop = comb(w, 2) - q
    prs = [(i, j) for i in range(w) for j in range(i + 1, w) if not (i == 0 and 1 <= j <= drop)]
    assert len(prs) == q
    # elements: ('T',), ('a',p), ('c',l,e), ('b',l), ('B',)
    elems = [("T",)] + [("a", p) for p in range(n)] + [("c", l, e) for l in range(n) for e in range(q)] + \
        [("b", l) for l in range(n)] + [("B",)]
    idx = {x: i for i, x in enumerate(elems)}
    M = len(elems)
    # upset[i] = set of elements >= i (as bitmask)
    def online(l, p):
        return (p - l) % n in D
    up = [0] * M
    def bit(x):
        return 1 << idx[x]
    for x in elems:
        s = bit(x) | bit(("T",))
        if x[0] == "a":
            pass
        elif x[0] == "c":
            l, e = x[1], x[2]
            i, j = prs[e]
            s |= bit(("a", (l + D[i]) % n)) | bit(("a", (l + D[j]) % n))
        elif x[0] == "b":
            l = x[1]
            for p in range(n):
                if online(l, p):
                    s |= bit(("a", p))
            for e in range(q):
                s |= bit(("c", l, e))
        elif x[0] == "B":
            s = (1 << M) - 1
        up[idx[x]] = s
    # partial order checks: transitivity
    trans = all((up[j] & ~up[i]) == 0 for i in range(M) for j in range(M) if (up[i] >> j) & 1)
    # down sets
    down = [0] * M
    for i in range(M):
        for j in range(M):
            if (up[i] >> j) & 1:
                down[j] |= 1 << i
    # meets: common lower bounds must contain a greatest element g with down[g] == common
    lattice = True
    meet = {}
    for i in range(M):
        for j in range(i, M):
            c = down[i] & down[j]
            g = None
            cc = c
            while cc:
                lb = cc & -cc
                k = lb.bit_length() - 1
                if down[k] == c:
                    g = k
                    break
                cc ^= lb
            if g is None:
                lattice = False
            meet[(i, j)] = g
    # Mobius mu(v) = mu(v, top), computed top-down by up-set size
    order = sorted(range(M), key=lambda i: bin(up[i]).count("1"))
    mu = [0] * M
    for i in order:
        if elems[i] == ("T",):
            mu[i] = 1
        else:
            mu[i] = -sum(mu[j] for j in range(M) if j != i and (up[i] >> j) & 1)
    ok_mu = all(mu[idx[("a", p)]] == -1 for p in range(n)) and \
        all(mu[idx[("c", l, e)]] == 1 for l in range(n) for e in range(q)) and \
        all(mu[idx[("b", l)]] == 0 for l in range(n))
    # every element except top is a meet of atoms (Remark 3.4 link)
    atoms = [idx[("a", p)] for p in range(n)]
    gen = set(atoms)
    for x in atoms:
        for y in atoms:
            gen.add(meet[(min(x, y), max(x, y))])
    gen2 = set(gen)
    for x in gen:
        for y in gen:
            gen2.add(meet[(min(x, y), max(x, y))])
    meets_ok = all(i in gen2 for i in range(M) if elems[i] != ("T",))
    check(trans and lattice, f"PG(2,{q}) lattice (|D|={q+1}, w={w}, {M} elements): partial order and all meets exist")
    check(M == 1 + n + n * q + n + 1, f"PG(2,{q}) element count formula")
    check(ok_mu, f"PG(2,{q}): mu(atom) = -1, mu(cc) = 1, mu(bb) = 0")
    check(meets_ok, f"PG(2,{q}): every element other than top is a meet of atoms")


for q in ([3, 5, 7] if "--more" in sys.argv else [3, 5]):
    brute(q)

print()
if FAIL:
    print(f"{len(FAIL)} check(s) FAILED")
    sys.exit(1)
print("All NCI-4 checks passed.")
