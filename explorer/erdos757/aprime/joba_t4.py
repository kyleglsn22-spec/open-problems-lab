"""Idea-seat on-call 37, check T4: the closed form for the best move with a given delete set D (pure graphs).
Claim: max over S of [W(M) - W(R)] - 3|D| = e(D) + 3 f0 + f1, where e(D) = edges meeting D, f0 = points outside D
all of whose edges meet D, f1 = edges missing D that contain a point all of whose OTHER edges meet D.
Checked exhaustively over all S, for every D with |D| <= 2, on all connected Q8-free classes up to 10 points.
usage: python3 joba_t4.py CLASSES_PKL NMAX
CLASSES_PKL is the list written by `python3 make_classes_pkl.py 12 classes_12.pkl` (all connected Q8-free members
of C up to 12 points, 118,969 classes; not in git, about 55 minutes). The committed log used NMAX = 10."""
import collections, itertools, pickle, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
WT = {3: 1, 2: 3, 1: 6}
st = collections.Counter(); bad = []
NMAX = int(sys.argv[2])
for n, E in pickle.load(open(sys.argv[1], 'rb')):
    if n > NMAX: continue
    E = [set(e) for e in E]
    for k in (1, 2):
        for D in itertools.combinations(range(n), k):
            Ds = set(D); hit = [bool(e & Ds) for e in E]
            eD = sum(hit); rest = [v for v in range(n) if v not in Ds]
            f0 = sum(1 for v in rest if all(hit[i] for i, e in enumerate(E) if v in e))
            f1 = sum(1 for i, e in enumerate(E) if not hit[i] and any(all(hit[j] for j, g in enumerate(E) if v in g and j != i) for v in e))
            best = None
            unhit = [e for i, e in enumerate(E) if not hit[i]]
            for r in range(len(rest) + 1):
                for S in itertools.combinations(rest, r):
                    Ss = set(S)
                    if any(e <= Ss for e in unhit): continue
                    drop = 3 * r + sum(WT[3] - WT[len(e - Ss)] for e in unhit)
                    best = drop if best is None or drop > best else best
            val = eD + best  # (3|D| + e(D) + shrink drop) - 3|D|
            ok = val == eD + 3 * f0 + f1
            st[('|D|', k, 'formula matches', ok)] += 1
            if not ok and len(bad) < 5: bad.append((n, [tuple(sorted(e)) for e in E], D, val, eD + 3 * f0 + f1))
for k, v in sorted(st.items(), key=str): print("   ", k, v)
print("mismatches:", bad)
