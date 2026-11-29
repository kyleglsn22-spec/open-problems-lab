"""NCI-4: Wilhelm's lattice over the projective plane PG(2,61), 238,331 elements, no winning da-tree.
Standard library only, exact integer arithmetic. Checks:
  (1) a Singer perfect difference set D mod n = q^2+q+1 (computed from a primitive cubic over GF(q));
      D equals the list `Dl` in Lab/NCI/PG/Plane.lean;
  (2) the marking m(l) = l + D[0..11]: every line has 12 marked points, every point is marked by exactly 12 lines;
  (3) the lattice size n + n*q + n + 2 (q level-2 elements per line, so mu(b_l) = 0) and C(12,2) = 66 >= q;
  (4) each of the four templates (same numbers as Lab/NCI/PG/Count.lean) holds on all x + y <= q+1;
  (5) every crossing size pair (a, b), b <= a <= k-1 < k <= a+b, is ruled out by some template.
usage: python3 pg.py"""
import itertools, os
from math import comb

q, w, d, k = 61, 12, 12, 146
n = q * q + q + 1
r = q + 1

def singer(p):
    """Perfect difference set mod p^2+p+1 from a primitive cubic over GF(p) (p prime)."""
    N = p ** 3 - 1
    def mul(u, v, c):
        prod = [0] * 5
        for i in range(3):
            for j in range(3):
                prod[i + j] = (prod[i + j] + u[i] * v[j]) % p
        for deg in (4, 3):
            t = prod[deg]; prod[deg] = 0
            for s in range(3):
                prod[deg - 3 + s] = (prod[deg - 3 + s] + t * c[s]) % p
        return tuple(prod[:3])
    def pw(u, e, c):
        res = (1, 0, 0)
        while e:
            if e & 1: res = mul(res, u, c)
            u = mul(u, u, c); e >>= 1
        return res
    fac = [f for f in range(2, N + 1) if N % f == 0 and all(f % g for g in range(2, int(f ** .5) + 1))]
    for c in itertools.product(range(p), repeat=3):
        if c[0] and pw((0, 1, 0), N, c) == (1, 0, 0) and all(pw((0, 1, 0), N // f, c) != (1, 0, 0) for f in fac):
            break
    D, u = [], (1, 0, 0)
    for i in range(p * p + p + 1):
        if u[2] == 0: D.append(i)
        u = mul(u, (0, 1, 0), c)
    return D

# (Z1, Z2, Z3, U0, U1, U2, U3, U4, U5):  Z1[x>=2] + Z2[y>=2] + Z3 f(x,y) >= U0 + U1 x + U2 x(x-1) + U3 y + U4 y(y-1) + U5 xy
TEMPLATES = [(0, 0, 54, -28, 28, -9, 28, -9, 8),
             (1482, 0, 4446, -2496, 2496, -494, 2496, -741, 456),
             (6, 0, 18, -16, 16, -2, 16, -3, -4),
             (6, 0, 6, -8, 8, -1, 8, -3, -2)]

def f(x, y): return (x >= 2) + (y >= 2) + (x == 1 and y == 1)

def good(t):
    Z1, Z2, Z3, U0, U1, U2, U3, U4, U5 = t
    return all(Z1 * (x >= 2) + Z2 * (y >= 2) + Z3 * f(x, y) >= U0 + U1 * x + U2 * x * (x - 1) + U3 * y + U4 * y * (y - 1) + U5 * x * y
               for x in range(r + 1) for y in range(r + 1 - x))

def excluded(t, a, b):
    """Summed template: budget d*((Z1+Z3)a + (Z2+Z3)b) must be >= n U0 + r U1 a + U2 a(a-1) + r U3 b + U4 b(b-1) + U5 ab."""
    Z1, Z2, Z3, U0, U1, U2, U3, U4, U5 = t
    return d * ((Z1 + Z3) * a + (Z2 + Z3) * b) < n * U0 + r * U1 * a + U2 * a * (a - 1) + r * U3 * b + U4 * b * (b - 1) + U5 * a * b

if __name__ == '__main__':
    D = singer(q)
    assert len(D) == r and len({(x - y) % n for x in D for y in D if x != y}) == n - 1
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'Lab', 'NCI', 'PG', 'Plane.lean')
    if os.path.exists(path):
        lean = open(path, encoding='utf-8').read()
        Dl = eval(lean.split('def Dl : List ℕ := ')[1].split('\n')[0])
        assert Dl == D, "Lean list differs"
        print("(1) Lean Dl matches the Singer difference set")
    print(f"(1) perfect difference set mod {n}, size {len(D)}: every nonzero residue is a difference exactly once")
    Dm = D[:w]
    marks = {}
    for l in range(n):
        for x in Dm:
            marks[(l + x) % n] = marks.get((l + x) % n, 0) + 1
    assert set(marks.values()) == {w} and len(marks) == n
    print(f"(2) every line has {w} marked points; every point is marked by exactly {w} lines")
    assert comb(w, 2) >= q and w <= r - 2
    size = n + n * q + n + 2
    print(f"(3) C({w},2) = {comb(w,2)} >= q = {q}; lattice size = {n} + {n}*{q} + {n} + 2 = {size}")
    assert size == 238331
    assert all(good(t) for t in TEMPLATES)
    print("(4) all four templates hold on every x + y <=", r)
    pairs = [(a, b) for a in range(1, k) for b in range(0, a + 1) if a + b >= k]
    bad = [(a, b) for a, b in pairs if not any(excluded(t, a, b) for t in TEMPLATES)]
    assert not bad, bad[:5]
    print(f"(5) all {len(pairs)} crossing size pairs (b <= a <= {k-1}, a+b >= {k}) are ruled out")
    print("OK")
