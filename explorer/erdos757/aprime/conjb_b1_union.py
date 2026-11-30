"""On-call 22 item 1: (B1) piece search over DISCONNECTED R that become connected once the three pairs are added.

R is a disjoint union of 2 to 4 components, each a connected Q8-free member of C (from the class list) or an isolated
point; total at most NMAX points; slack in a (B1) regime. The three pairs must join all components. Conditions and
output as in conjb_b1_search.py (which covers connected R).
usage: python3 conjb_b1_union.py NMAX classes.pkl
"""
import collections, itertools, os, pickle, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
NMAX = int(sys.argv[1]); PKL = sys.argv[2]; sys.argv = [sys.argv[0], str(NMAX)]
from conjb_b1_search import search, report, regime
from aprime_core import alpha

REG = {s for s in range(0, 40) if regime(s)}


def main():
    cl = pickle.load(open(PKL, 'rb'))
    comps = [(1, (), 1)]  # isolated point: n = 1, tau = 0, slack 3
    for n, E in cl:
        if n <= NMAX - 1:
            a = alpha(n, E); comps.append((n, E, a))
    sl = [3 * n + len(E) - 9 * (n - a) for n, E, a in comps]
    idx = sorted(range(len(comps)), key=lambda i: (comps[i][0], sl[i]))
    st = collections.Counter(); surv = collections.defaultdict(list)
    maxs = max(REG)
    def rec(start, chosen, ntot, stot):
        if len(chosen) >= 2 and stot in REG:
            # build union
            E = []; a = 0; lab = []; off = 0
            for c, i in enumerate(chosen):
                n, Ei, ai = comps[i]
                E += [tuple(v + off for v in e) for e in Ei]; a += ai; lab += [c] * n; off += n
            st['unions ' + regime(stot)] += 1
            for reg, x in search(off, tuple(E), a, stot, need_connect=lab): surv[reg].append(x)
        if len(chosen) == 4: return
        for j in range(start, len(idx)):
            i = idx[j]; n = comps[i][0]
            if ntot + n > NMAX: break
            if stot + sl[i] > maxs: continue
            rec(j, chosen + [i], ntot + n, stot + sl[i])
    rec(0, [], 0, 0)
    report(st, surv)


if __name__ == "__main__":
    main()
