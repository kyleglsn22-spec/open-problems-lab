"""(B1) by accounting (GAD.md §G14): one outside piece R with three one-door links, in CONJB Part I under (K1), (K2),
c != 14. Exhaustive enumeration (plain Python, no solver) of every piece profile (s, c) and every hull profile a(D)
that satisfy the constraints below; prints the survivors.

Hull side (a(D) = 4c + 3 - 9 tau_Z(D), D a set of doors):
  (H0) a(empty) >= -1 (Lemma C0, L != Y).            (H1) a(d) >= -3 for each door (Lemma C1, c != 14).
  (H2) a(D + d) is a(D) or a(D) - 9; all values are congruent mod 9.
  (H3) every pair has a_ij >= -9 (G12/G13 count, k >= 3 deleted edges).
  (H4) doors not collinear: some pair has a_ij >= -8 (Lemma D2).
  (H5) doors collinear: a(empty) = max_i a(i) (the door edge must be met); a(empty) = -1 forces a_ij = -1 (G11).
Piece side (s = s(R), c(U) = extra transversal points to meet the pairs of the links in U):
  (c)  c(empty) = 0, c(U) <= c(U + i) <= c(U) + 1.
  (V)  R_V = R + leaf edges on the pairs of V: s + 4|V| - 9c(V) >= 1. Forced points of R_V: the leaf of i in V when
       c(V - i) = c(V); both points of the pair of k not in V when min over Z in V of |Z| + c((V - Z) + k) > c(V)
       (a minimum transversal of R_V through a point of P_k would restrict to a cheaper cover). f >= 1, 2, 3 forced
       points give s(R_V) >= 3, 6, 7 (Lemma 8, Lemmas 9/14, Theorem 10). V = empty is R itself.
  (FP) s = 0: c(U) = 0 for |U| <= 2 (README Fact P, blocks are independent).
  (T)  tripod on the three leaves: s + 13 - 9g >= 0 with g = min over nonempty Z of |Z| + c(V - Z), unless the
       triple is exempt (a star whose outer points form an edge of R, Lemma T3). With collinear doors no triple is
       exempt (G9(c): that edge would make F7 in L).
Exact formula: for every D, a(D) + s + 3 - 9 c(links whose door is not in D) <= -2.
With the argument c14, (H1) is relaxed to a(d) >= -4 (C1 at c = 14, where Z - d may be a 14-point block).
usage: python3 gad_b1_acct.py [c14]
"""
import itertools, sys
C14 = 'c14' in sys.argv[1:]

L = (0, 1, 2)
SUBS = [U for r in range(4) for U in itertools.combinations(L, r)]


def c_functions():
    out = []
    for vals in itertools.product(range(4), repeat=len(SUBS)):
        c = dict(zip(SUBS, vals))
        if c[()] != 0 or any(c[U] > len(U) for U in SUBS): continue
        ok = True
        for U in SUBS:
            for i in L:
                if i in U: continue
                V = tuple(sorted(U + (i,)))
                if not (c[U] <= c[V] <= c[U] + 1): ok = False
        if ok: out.append(c)
    return out


def piece_ok(s, c, collinear):
    if s == 0 and any(c[U] for U in SUBS if 1 <= len(U) <= 2): return False
    for V in SUBS:
        sv = s + 4 * len(V) - 9 * c[V]
        if V and sv < 1: return False
        f = sum(1 for i in V if c[tuple(x for x in V if x != i)] == c[V])
        for k in L:
            if k in V: continue
            mn = min(len(Z) + c[tuple(sorted(tuple(x for x in V if x not in Z) + (k,)))]
                     for r in range(len(V) + 1) for Z in itertools.combinations(V, r))
            if mn > c[V]: f += 2
        if f >= 1 and sv < 3: return False
        if f >= 2 and sv < 6: return False
        if f >= 3 and sv < 7: return False
    if collinear:
        g = min(len(Z) + c[tuple(x for x in L if x not in Z)] for r in (1, 2, 3) for Z in itertools.combinations(L, r))
        if s + 13 - 9 * g < 0: return False
    return True


def hull_profiles(collinear):
    out = []
    for a0 in range(-1, 40):
        # a(D) = a0 - 9 q(D), q monotone with steps 0/1
        for q in itertools.product(range(4), repeat=len(SUBS) - 1):
            qq = dict(zip(SUBS[1:], q)); qq[()] = 0
            if any(qq[U] > len(U) for U in SUBS): continue
            if any(not (qq[U] <= qq[tuple(sorted(U + (i,)))] <= qq[U] + 1) for U in SUBS for i in L if i not in U):
                continue
            a = {U: a0 - 9 * qq[U] for U in SUBS}
            pairs = [U for U in SUBS if len(U) == 2]
            if any(a[(d,)] < (-4 if C14 else -3) for d in L) or any(a[p] < -9 for p in pairs): continue
            if collinear:
                if a0 != max(a[(d,)] for d in L): continue
                if a0 == -1 and any(a[p] != -1 for p in pairs): continue
            elif max(a[p] for p in pairs) < -8: continue
            out.append(a)
    return out


def main():
    cs = c_functions()
    for collinear in (False, True):
        hs = hull_profiles(collinear); surv = []
        for s in range(0, 60):
            for c in cs:
                if not piece_ok(s, c, collinear): continue
                for a in hs:
                    if all(a[D] + s + 3 - 9 * c[tuple(i for i in L if i not in D)] <= -2 for D in SUBS):
                        surv.append((s, c, a))
        print(("collinear" if collinear else "non-collinear") + f" doors: {len(cs)} c-functions, {len(hs)} hull "
              f"profiles, {len(surv)} survivors", flush=True)
        for s, c, a in surv:
            print("  s =", s, "c =", {U: c[U] for U in SUBS if U}, "a =", a)


if __name__ == "__main__":
    main()
