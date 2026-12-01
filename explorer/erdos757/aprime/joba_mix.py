"""Idea-seat on-call 35, falsifier tests M1, M3, M4 for MIX (mixed 2/3-graph induction).
For H in Q and an independent set I: H/I has vertex set V - I and edges e - I (sizes 3, 2, 1; a size-1 edge is
counted once per original edge), tau_I = least transversal of H disjoint from I.
MIX-slack(H, I) = 3(n - |I|) + m3 + w2*m2 + w1*m1 - 9*tau_I with (w2, w1) = (3, 6).  MIX claims >= 0.
M1: every connected Q8-free member of C up to NMAX points (cached list), EVERY independent set I (bitmask DP).
M3: the near-tight classes of slack <= 2 (blocks included), every independent I with |I| <= 2 (SAT).
M4: least s(H) + 2 d(v) over vertices v lying in every minimum transversal (I = {v} case), on both sets.
For violators we also record (|I|, m3, m2, m1) so the LP for (w2, w1) can be set up (M2).
usage: python3 joba_mix.py CLASSES_PKL NMAX
CLASSES_PKL is the list written by `python3 make_classes_pkl.py 12 classes_12.pkl` (all connected Q8-free members
of C up to 12 points, 118,969 classes; not in git, about 55 minutes). The committed log used NMAX = 11."""
import collections, itertools, pickle, os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from aprime_core import alpha
from joba_cuts import all_classes
W2, W1 = 3, 6


def mix_all(n, E):
    N = 1 << n; S = np.arange(N, dtype=np.int64)
    em = [sum(1 << v for v in e) for e in E]
    isT = np.ones(N, dtype=bool)
    for mk in em: isT &= (S & mk) != 0
    pop = np.zeros(N, dtype=np.int64)
    for v in range(n): pop += (S >> v) & 1
    big = 99
    f = np.where(isT, pop, big)          # f[U] = least transversal inside U
    for v in range(n):
        b = 1 << v; idx = S[(S & b) != 0]
        f[idx] = np.minimum(f[idx], f[idx ^ b])
    full = N - 1
    indep = np.ones(N, dtype=bool)
    for mk in em: indep &= (S & mk) != mk
    I = S[indep]
    tauI = f[full ^ I]
    k = np.zeros(len(I), dtype=np.int64); m = [np.zeros(len(I), dtype=np.int64) for _ in range(4)]
    for mk in em:
        c = np.zeros(len(I), dtype=np.int64)
        for v in range(n):
            if (mk >> v) & 1: c += (I >> v) & 1
        for j in range(3): m[j] += (c == j)
    pI = pop[I]
    ms = 3 * (n - pI) + m[0] + W2 * m[1] + W1 * m[2] - 9 * tauI
    return I, pI, m, tauI, ms


def main():
    NMAX = int(sys.argv[2])
    M1 = collections.Counter(); viol = collections.Counter(); vex = {}; tight = collections.Counter(); M4 = collections.Counter()
    for n, E in pickle.load(open(sys.argv[1], 'rb')):
        if n > NMAX: continue
        E = list(E); I, pI, m, tauI, ms = mix_all(n, E)
        s0 = int(ms[0])  # I = empty is first (mask 0)
        M1[('least MIX-slack', int(ms.min()))] += 1
        for j in np.nonzero(ms < 0)[0]:
            key = (int(pI[j]), int(m[0][j]), int(m[1][j]), int(m[2][j]), int(ms[j]))
            viol[key] += 1; vex.setdefault(key, (n, E, [v for v in range(n) if (int(I[j]) >> v) & 1]))
        for j in np.nonzero(ms == 0)[0]:
            if pI[j] > 0: tight[(n, int(pI[j]), int(m[1][j]), int(m[2][j]))] += 1
        d = collections.Counter(v for e in E for v in e)
        tau0 = int(tauI[0])
        for j in np.nonzero(pI == 1)[0]:
            v = int(I[j]).bit_length() - 1
            if int(tauI[j]) == tau0 + 1: M4[('essential v', 's + 2d', s0 + 2 * d[v])] += 1
    print(f"M1: connected Q8-free classes up to {NMAX} points, all independent I")
    for k, v in sorted(M1.items()): print("   ", k, v)
    print("M1 violators (|I|, m3, m2, m1, MIX-slack) -> count:"); [print("   ", k, v) for k, v in sorted(viol.items())]
    print("M1 violator examples:"); [print("   ", k, v) for k, v in sorted(vex.items())[:15]]
    print("M1 tight cases with I nonempty (n, |I|, m2, m1) -> count:"); [print("   ", k, v) for k, v in sorted(tight.items())]
    print("M4 (small classes):"); [print("   ", k, v) for k, v in sorted(M4.items(), key=str)]
    # M3
    M3 = collections.Counter(); M3v = {}; M4b = collections.Counter()
    for n, E, s, q8 in all_classes():
        if s > 2 or q8: continue
        E = list(E); tau0 = n - alpha(n, E); d = collections.Counter(v for e in E for v in e)
        for r in (1, 2):
            for Iset in itertools.combinations(range(n), r):
                if any(set(e) <= set(Iset) for e in E): continue
                keep = [v for v in range(n) if v not in Iset]; idx = {v: i for i, v in enumerate(keep)}
                Es = [tuple(idx[v] for v in e if v not in Iset) for e in E]
                cnt = collections.Counter(len(e) for e in Es)
                tI = len(keep) - alpha(len(keep), Es)
                ms = 3 * len(keep) + cnt[3] + W2 * cnt[2] + W1 * cnt[1] - 9 * tI
                M3[('slack', s, 'n', n, '|I|', r, 'least MIX-slack')] = min(M3.get(('slack', s, 'n', n, '|I|', r, 'least MIX-slack'), 99), ms)
                if ms < 0: M3v.setdefault((s, n, r, cnt[3], cnt[2], cnt[1], ms), (E, Iset))
                if r == 1 and tI == tau0 + 1: M4b[('slack', s, 'essential v', 's + 2d', s + 2 * d[Iset[0]])] += 1
    print("M3: near-tight classes (slack <= 2), |I| <= 2:"); [print("   ", k, v) for k, v in sorted(M3.items(), key=str)]
    print("M3 violators:"); [print("   ", k, v) for k, v in sorted(M3v.items())[:15]]
    print("M4 (near-tight):"); [print("   ", k, v) for k, v in sorted(M4b.items(), key=str)]


if __name__ == '__main__':
    main()
