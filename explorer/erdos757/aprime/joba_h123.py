"""Idea-seat on-call 33, checks H1-H3 (Lemma CAP and Lemma FLEX).
H1: star edges xyz (pencil x y0 a, y y0 b, z y0 c) in the blocks and slack-1 atoms: j = d(y0) - 3 and the cell
    (n, m, tau, slack) of N = H - {x,y,z,y0}, and whether N is an atom (leafless, no <= 2-edge cut).
H2: Lemma FLEX on the larger-slack sides R of all 2-edge cuts of the slack-1 classes (near-tight log and the cached
    17/19-point lists), for every forced non-adjacent pair P of R (no minimum transversal meets P) with s(R) <= 7:
    is every point u in a (tau+1)-transversal meeting P (proved), and which pairs u, w are in no common one?
H3: caps on slack-1 classes N at 17 points and the 19-point sample: new points x, y, z, y0, edges xyz, x y0 a,
    y y0 b, z y0 c, y0 Q1 (Q1 a pair of N not inside an edge of N, disjoint from {a,b,c}). Is there always a minimum
    transversal of N meeting Q1 and containing two of a, b, c?  For failures: is H in Q, and its slack.
usage: python3 joba_h123.py"""
import collections, itertools, pickle, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from aprime_core import H as HG, has_q8, has_f7, alpha
from conjb_ext20_core import max_indep_sets
from joba_cuts import all_classes
from joba_cuts2 import slack, tau
from joba_g1 import cuts, leafless
from joba_d2 import sparse_ok


def relabel(pts, E):
    pts = sorted(pts); idx = {v: i for i, v in enumerate(pts)}
    return len(pts), [tuple(sorted(idx[v] for v in e)) for e in E if set(e) <= set(pts)]


def mts(n, E):
    a = alpha(n, E); return [frozenset(range(n)) - S for S in max_indep_sets(n, E, a)], n - a


SAMPLES = [('/home/user/work/slack1_17.pkl', 17), ('/home/user/work/slack1_19s.pkl', 19)]
def main():
    H1 = collections.Counter(); H2 = collections.Counter(); H3 = collections.Counter(); H3ex = {}

    # H1
    for n, E, s, q8 in all_classes():
        if s > 1 or q8 or not leafless(n, E) or cuts(n, E): continue
        d = collections.Counter(v for e in E for v in e)
        for e in E:
            if any(d[v] != 2 for v in e): continue
            pairs = [set([f for f in E if v in f and f != e][0]) - {v} for v in e]
            com = pairs[0] & pairs[1] & pairs[2]
            if not com: continue
            y0 = com.pop(); j = d[y0] - 3
            nN, EN = relabel([v for v in range(n) if v not in set(e) | {y0}], E)
            tN = nN - alpha(nN, EN)
            H1[('blocks' if s == 0 else 'slack 1', n, 'j', j, 'N cell (n,m,tau)', (nN, len(EN), tN), 's(N)', 3 * nN + len(EN) - 9 * tN,
                'N atom' if leafless(nN, EN) and not cuts(nN, EN) else 'N not an atom')] += 1

    # H2
    Rseen = set()
    def all_slack1():
        for n, E, s, q8 in all_classes():
            if s == 1 and not q8: yield n, list(E)
        for path, _ in SAMPLES:
            for n, E in pickle.load(open(path, 'rb')): yield n, [tuple(e) for e in E]
    for n, E in all_slack1():
        for k, A, B in cuts(n, E):
            R = A if slack(sorted(A), E) >= slack(sorted(B), E) else B
            nR, ER = relabel(R, E); key = (nR, tuple(sorted(ER)))
            if key in Rseen: continue
            Rseen.add(key)
            sR = 3 * nR + len(ER) - 9 * (nR - alpha(nR, ER))
            if sR > 7: continue
            M, tR = mts(nR, ER)
            a = nR - tR; T1 = [frozenset(range(nR)) - S for S in max_indep_sets(nR, ER, a - 1)]
            dR = collections.Counter(v for e in ER for v in e)
            for P in itertools.combinations(range(nR), 2):
                if any(set(P) <= set(e) for e in ER) or any(set(P) & T for T in M): continue
                TP = [T for T in T1 if set(P) & T]
                if not TP: H2[('s(R)', sR, 'no (tau+1)-transversal meets P')] += 1; continue
                single = all(any(u in T for T in TP) for u in range(nR))
                fails = collections.Counter()
                for u, w in itertools.combinations(range(nR), 2):
                    if any(u in T and w in T for T in TP): continue
                    adj = any(u in e and w in e for e in ER)
                    dsum = dR[u] + dR[w] + sum(1 for x in (u, w) if x in P)
                    fails[('adjacent' if adj else 'non-adjacent', 'deg sum in R_P <= 5' if dsum <= 5 else 'deg sum >= 6')] += 1
                H2[('s(R)', sR, 'FLEX single holds', single, 'pair failures', tuple(sorted(fails.items())))] += 1
    H2[('distinct R sides', len(Rseen))] += 0

    # H3
    for path, nn in SAMPLES:
        for n, E in pickle.load(open(path, 'rb')):
            E = [tuple(e) for e in E]
            if not leafless(n, E): H3[(nn, 'N has a leaf (skipped)')] += 1; continue
            M, tN = mts(n, E); sN = 3 * n + len(E) - 9 * tN
            bit = {v: sum(1 << i for i, T in enumerate(M) if v in T) for v in range(n)}
            co = {frozenset(p) for e in E for p in itertools.combinations(e, 2)}
            Qs = [Q for Q in itertools.combinations(range(n), 2) if frozenset(Q) not in co]
            for a, b, c in itertools.combinations(range(n), 3):
                for Q in Qs:
                    if set(Q) & {a, b, c}: continue
                    mq = bit[Q[0]] | bit[Q[1]]
                    if any(bit[u] & bit[w] & mq for u, w in ((a, b), (a, c), (b, c))):
                        H3[(nn, 'routable')] += 1; continue
                    x, y, z, y0 = n, n + 1, n + 2, n + 3
                    EH = sorted(E + [(x, y, z), (a, x, y0), (b, y, y0), (c, z, y0), tuple(sorted((Q[0], Q[1], y0)))])
                    nH = n + 4; h = HG(nH)
                    for f in EH: h.add(f)
                    inQ = sparse_ok(nH, EH) and not has_f7(h) and not has_q8(h)
                    sH = 3 * nH + len(EH) - 9 * (nH - alpha(nH, EH))
                    H3[(nn, 'FAIL', 'H in Q' if inQ else 'H not in Q', 's(H)', sH)] += 1
                    H3ex.setdefault((nn, inQ, sH), (n, E, (a, b, c), Q))
    print("H1:"); [print("   ", k, v) for k, v in sorted(H1.items(), key=str)]
    print("H2:"); [print("   ", k, v) for k, v in sorted(H2.items(), key=str)]
    print("H3:"); [print("   ", k, v) for k, v in sorted(H3.items(), key=str)]
    print("H3 failure examples:"); [print("   ", k, v) for k, v in H3ex.items()]


if __name__ == '__main__':
    main()
