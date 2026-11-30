#!/usr/bin/env python3
"""Independent check for KN-1732 (Kourovka 17.32, arXiv 2608.29219 Answer 8.2).

Words in F2 = <x, y> are lists of (letter, ±1). Checks:
1. phi(x) = yx, phi(y) = x and psi(x) = y, psi(y) = x y^-1 are mutually inverse on generators.
2. phi(w) = y x x, phi^2(w) = x y x y x for w = xy.
3. x = w^-2 phi^2(w) and y = x^-1 w (free reduction).
4. pi: x -> (0 1 2), y -> (1 2) in S3: pi(w) = pi(phi w) = (0 1), so <w, phi w> maps into a subgroup of
   order 2 (computed by closure), while pi is onto S3 (order 6).
"""

def red(w):
    out = []
    for a in w:
        if out and out[-1][0] == a[0] and out[-1][1] == -a[1]:
            out.pop()
        else:
            out.append(a)
    return out

def inv(w):
    return [(l, -e) for (l, e) in reversed(w)]

X, Y = [('x', 1)], [('y', 1)]

def subst(w, img):
    out = []
    for (l, e) in w:
        out += img[l] if e == 1 else inv(img[l])
    return red(out)

phi = {'x': Y + X, 'y': X}
psi = {'x': Y, 'y': X + inv(Y)}
for g in (X, Y):
    assert subst(subst(g, psi), phi) == g and subst(subst(g, phi), psi) == g
w = X + Y
pw = subst(w, phi); ppw = subst(pw, phi)
assert pw == Y + X + X and ppw == X + Y + X + Y + X
assert red(inv(w) + inv(w) + ppw) == X
assert red(inv(X) + w) == Y
print("phi is an automorphism; x = w^-2 phi^2(w), y = x^-1 w")

def comp(p, q):  # (p*q)(i) = p(q(i))
    return tuple(p[q[i]] for i in range(3))
def pinv(p):
    r = [0] * 3
    for i, v in enumerate(p):
        r[v] = i
    return tuple(r)
pi = {'x': (1, 2, 0), 'y': (0, 2, 1)}
def ev(w):
    r = (0, 1, 2)
    for (l, e) in w:
        r = comp(r, pi[l] if e == 1 else pinv(pi[l]))
    return r
def closure(gens):
    S = {(0, 1, 2)}; frontier = list(S)
    while frontier:
        a = frontier.pop()
        for g in gens:
            b = comp(a, g)
            if b not in S:
                S.add(b); frontier.append(b)
    return S
assert ev(w) == (1, 0, 2) and ev(pw) == (1, 0, 2)
assert len(closure([ev(w), ev(pw)])) == 2 and len(closure([pi['x'], pi['y']])) == 6
assert ev(X) not in closure([ev(w), ev(pw)])
print("pi(<w, phi w>) has order 2 < 6 = |pi(F2)|, so <w, phi w> is proper")
print("ALL CHECKS PASS")
