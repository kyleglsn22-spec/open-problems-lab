"""Erdős #757: alternating chains built from TWO different gadgets (idea card 3 in ../IDEAS.md).

Chain: A, B, A, B, ... Copy of B is the affine image with (min B, max B) -> ports (pA, qA) of A; the next copy of
A has (min A, max A) -> ports (pB, qB) of B. Each A adds nA - 2 points, each B adds nB - 2 points.
Certificate that the largest Sidon subset grows by at most G = gA + gB per (A, B) pair:
    W_A[s][t] <= gA + piB(t) - piA(s),      W_B[s][t] <= gB + piA(t) - piB(s)
(s = which of min, max are chosen, t = which of the two ports are chosen; W = most other points of the gadget
that an independent set with that boundary can use). Only gA + gB matters: piB is not normalised.

The single-gadget searches (ord.py) are the special case A = B. They found nothing below 5/9 for 12, 13, 14
points, but max-plus growth is not additive, so a pair can in principle do better than either gadget alone.
Targets below 5/9: (nA, nB, G) = (12, 12, 11), (11, 13, 11) -> 11/20;  (13, 13, 12) -> 6/11.

usage: python3 ord_pair.py nA nB G [time_limit_per_port_pair shard nshards PM] [--pairs results/pairs-nA-nB-G.json]
(--pairs: run only the mirror-orbit representatives written by pair_filter.py; see that file)
(--log FILE: resumable; write to FILE, skip pairs it already settles, rerun the same command after a crash)
self-test: python3 ord_pair.py selftest   (must print FOUND and SELFTEST PASS: the 5/9 gadgets, 10/18)
Each FOUND is a pair of gadgets that are separately (4,5)-sets with the certificate; the chain itself (no
relations across copies) is then checked by chain_pair() for a few levels by brute force.
"""
import sys, time, json, itertools, re, os
from itertools import combinations
from fractions import Fraction as Fr
from pysat.solvers import Cadical153, Glucose4
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from ord import conflict, relpattern


class Gadget:
    def __init__(self, n, tag, pool):
        self.n = n; self.tag = tag; self.pool = pool; self.ev = {}
        for j in range(1, n - 1):
            for i in range(j):
                for k in range(j + 1, n): self.ev[(i, j, k)] = pool.id(('e', tag, i, j, k))
        self.base = []
        for j in range(1, n - 1):
            lits = [self.ev[(i, j, k)] for i in range(j) for k in range(j + 1, n)]
            self.base += CardEnc.equals(lits, 1, vpool=pool, encoding=EncType.seqcounter).clauses
        pe = {}
        for e, x in self.ev.items():
            for pr in combinations(e, 2): pe.setdefault(pr, []).append(x)
        self.pe = pe
        for pr, l in pe.items():
            if len(l) > 1: self.base += CardEnc.atmost(l, 1, vpool=pool, encoding=EncType.seqcounter).clauses

    def growth(self, p, q, g, PS, PT, PM):
        """W[s][t] <= g + piT(t) - piS(s), potentials in order encoding P[(s, v)] <=> pi(s) >= v."""
        n = self.n; a, b = 0, n - 1; pool = self.pool; cl = []
        for x in self.pe.get((a, b), []):
            for z in self.pe.get(tuple(sorted((p, q))), []): cl.append([-x, -z])
        geS = lambda s, v: True if v <= 0 else (False if v > PM else PS[(s, v)])
        geT = lambda s, v: True if v <= 0 else (False if v > PM else PT[(s, v)])
        D = {}
        def Dlit(s, t, d):
            if (s, t, d) in D: return D[(s, t, d)]
            x = pool.id(('D', self.tag, p, q, s, t, d)); D[(s, t, d)] = x
            for v in range(0, PM + 1):
                A = geS(s, v); B = geT(t, v + d)
                if A is False or B is True: continue
                c = [-x]
                if A is not True: c.append(-A)
                if B is not False: c.append(B)
                cl.append(c)
            return x
        byset = {}
        for e, x in self.ev.items(): byset.setdefault(frozenset(e), []).append(x)
        others = [v for v in range(1, n - 1) if v not in (p, q)]
        for s in range(4):
            Sab = [v for v, bit in ((a, s >> 1), (b, s & 1)) if bit]
            for t in range(4):
                forced = [v for v, bit in ((p, t >> 1), (q, t & 1)) if bit]
                for k in range(len(forced), len(forced) + len(others) + 1):
                    d = k - g
                    if d <= -PM: continue
                    for X in combinations(others, k - len(forced)):
                        Y = set(X) | set(forced) | set(Sab)
                        lits = [x for tr, xs in byset.items() if tr <= Y for x in xs]
                        if d <= PM: lits.append(Dlit(s, t, d))
                        cl.append(lits)
        return cl

    def lifted(self, pattern):
        c = 1 + max(max(e) for e in pattern); out = []
        for S in combinations(range(self.n), c):
            cls = []; ok = True
            for (i, j, k) in pattern:
                e = (S[i], S[j], S[k])
                if e not in self.ev: ok = False; break
                cls.append(-self.ev[e])
            if ok: out.append(cls)
        return out


def potential(pool, name, PM, normalise):
    P = {(s, v): pool.id(('P', name, s, v)) for s in range(4) for v in range(1, PM + 1)}
    cl = [[-P[(s, v)], P[(s, v - 1)]] for s in range(4) for v in range(2, PM + 1)]
    if normalise: cl.append([-P[(s, 1)] for s in range(4)])
    return P, cl


def port_list(n):
    return [(p, q) for p in range(1, n - 1) for q in range(1, n - 1) if p != q]


def chain_pair(yA, portsA, yB, portsB, levels):
    """Explicit rational point set of the alternating chain with `levels` gadgets (A, B, A, ...)."""
    pts = set(); lo, hi = Fr(0), Fr(1)
    for L in range(levels):
        y, (p, q) = (yA, portsA) if L % 2 == 0 else (yB, portsB)
        span = Fr(y[-1] - y[0])
        img = [lo + (hi - lo) * Fr(v - y[0]) / span for v in y]
        pts |= set(img); lo, hi = img[p], img[q]
    return sorted(pts)


def search(nA, nB, G, tlim=None, shard=0, nshards=1, PM=6, conf=None, pairs=None, summary_line=True):
    conf = conf if conf is not None else {'A': [], 'B': []}
    if pairs is None:
        pairs = [(pa, pb) for pa in port_list(nA) for pb in port_list(nB)]
        if nA == nB: pairs = [(pa, pb) for pa, pb in pairs if pa <= pb]
        pairs = pairs[shard::nshards]
    gA = G // 2; gB = G - gA
    summary = {'UNSAT': 0, 'TIMEOUT': 0, 'FOUND': 0}
    for (pa, pb) in pairs:
        t0 = time.time(); pool = IDPool()
        A = Gadget(nA, 'A', pool); B = Gadget(nB, 'B', pool)
        PA, c1 = potential(pool, 'A', PM, True); PB, c2 = potential(pool, 'B', PM, False)
        S = (Glucose4 if tlim else Cadical153)(bootstrap_with=A.base + B.base + c1 + c2
              + A.growth(pa[0], pa[1], gA, PA, PB, PM) + B.growth(pb[0], pb[1], gB, PB, PA, PM))
        for tag, Gd in (('A', A), ('B', B)):
            for pat in conf[tag] + (conf['B' if tag == 'A' else 'A'] if True else []):
                for c in Gd.lifted(pat): S.add_clause(c)
        res = '?'; it = 0
        while True:
            it += 1
            if tlim:
                import threading
                left = tlim - (time.time() - t0)
                if left <= 0: res = 'TIMEOUT'; break
                tm = threading.Timer(left, lambda: S.interrupt()); tm.start()
                r = S.solve_limited(expect_interrupt=True); tm.cancel(); S.clear_interrupt()
                if r is None: res = 'TIMEOUT'; break
            else: r = S.solve()
            if not r: res = 'UNSAT'; break
            m = set(l for l in S.get_model() if l > 0)
            EA = [e for e, x in A.ev.items() if x in m]; EB = [e for e, x in B.ev.items() if x in m]
            cA, yA = conflict(nA, EA)
            bad = False
            if cA is not None:
                pat = relpattern(cA); conf['A'].append(pat); bad = True
                for Gd in (A, B):
                    for c in Gd.lifted(pat): S.add_clause(c)
            cB, yB = conflict(nB, EB)
            if cB is not None:
                pat = relpattern(cB); conf['B'].append(pat); bad = True
                for Gd in (A, B):
                    for c in Gd.lifted(pat): S.add_clause(c)
            if bad: continue
            res = 'FOUND'
            print("FOUND", json.dumps(dict(nA=nA, nB=nB, G=G, portsA=pa, portsB=pb, edgesA=EA, edgesB=EB,
                                           yA=[int(v) for v in yA], yB=[int(v) for v in yB])), flush=True)
            break
        summary[res] += 1
        print(f"nA={nA} nB={nB} G={G} portsA={pa} portsB={pb} -> {res} iters={it} "
              f"conflicts={len(conf['A']) + len(conf['B'])} {time.time() - t0:.1f}s", flush=True)
        if res == 'FOUND' and G * 9 >= 5 * (nA + nB - 4): break   # self-test mode: one find is enough
    if summary_line:
        print("SUMMARY", json.dumps(dict(nA=nA, nB=nB, G=G, shard=shard, nshards=nshards, PM=PM, tlim=tlim,
                                         port_pairs=len(pairs), **summary)), flush=True)
    return summary


def resumable(nA, nB, G, tl, sh, nsh, pm, pairs, logfile, pairs_file=None):
    """Run the slice into `logfile`, skipping pairs already settled there (UNSAT or FOUND), so a killed run can
    simply be started again with the same command. The first line of the log is a PARAMS header; resuming with
    different parameters is refused. Ends with one SUMMARY over the whole slice."""
    import hashlib
    params = dict(nA=nA, nB=nB, G=G, PM=pm, tlim=tl, shard=sh, nshards=nsh,
                  pairs_file=os.path.basename(pairs_file) if pairs_file else None, slice_len=len(pairs),
                  slice_sha=hashlib.sha256(json.dumps(pairs).encode()).hexdigest()[:16])
    header = "PARAMS " + json.dumps(params, sort_keys=True)
    rx = re.compile(rf"^nA={nA} nB={nB} G={G} portsA=\((\d+), (\d+)\) portsB=\((\d+), (\d+)\) -> "
                    r"(UNSAT|FOUND|TIMEOUT) ", re.M)
    done = {}; fresh = True
    if os.path.exists(logfile) and os.path.getsize(logfile) > 0:
        with open(logfile) as f: text = f.read()
        first = text.split("\n", 1)[0]
        if first != header:
            sys.exit(f"refusing to resume: {logfile} was written with different parameters\n  log:  {first}\n  now:  {header}")
        fresh = False
        for m in rx.finditer(text):
            a, b, c, d, r = m.groups()
            if r != 'TIMEOUT': done[((int(a), int(b)), (int(c), int(d)))] = r
    done = {x: r for x, r in done.items() if x in set(pairs)}
    todo = [x for x in pairs if x not in done]
    with open(logfile, 'a', buffering=1) as out:
        old = sys.stdout; sys.stdout = out
        try:
            if fresh: print(header, flush=True)
            else: print("", flush=True)   # ends a line torn by a kill, so the next result starts on its own line
            if done: print(f"RESUME {len(done)} of {len(pairs)} pairs already settled in this log", flush=True)
            if todo: search(nA, nB, G, tl, sh, nsh, pm, pairs=todo, summary_line=False)
            with open(logfile) as f:
                for m in rx.finditer(f.read()):
                    a, b, c, d, r = m.groups()
                    if ((int(a), int(b)), (int(c), int(d))) in set(pairs): done[((int(a), int(b)), (int(c), int(d)))] = r
            summ = {k: sum(1 for x in pairs if done.get(x) == k) for k in ('UNSAT', 'TIMEOUT', 'FOUND')}
            missing = sum(1 for x in pairs if x not in done)
            print("SUMMARY", json.dumps(dict(nA=nA, nB=nB, G=G, shard=sh, nshards=nsh, PM=pm, tlim=tl,
                                             port_pairs=len(pairs), **summ, missing=missing)), flush=True)
        finally:
            sys.stdout = old


if __name__ == "__main__":
    if sys.argv[1] == "selftest":
        # known answer: the 5/9 family (two copies of an 11-point gadget, ports at positions 5 and 7), 10/18
        r = search(11, 11, 10, None, pairs=[((5, 7), (5, 7))])
        print("SELFTEST PASS" if r['FOUND'] == 1 else "SELFTEST FAIL"); sys.exit(0)
    pairs = None; pairs_file = None
    if '--pairs' in sys.argv:   # orbit representatives from pair_filter.py (mirror-symmetry reduced list)
        i = sys.argv.index('--pairs'); fn = pairs_file = sys.argv[i + 1]; del sys.argv[i:i + 2]
        with open(fn) as f: pairs = [tuple(map(tuple, x)) for x in json.load(f)['pairs']]
    logfile = None
    if '--log' in sys.argv:     # resumable mode: append to this file and skip pairs it already settles
        i = sys.argv.index('--log'); logfile = sys.argv[i + 1]; del sys.argv[i:i + 2]
    nA, nB, G = map(int, sys.argv[1:4])
    tl = float(sys.argv[4]) if len(sys.argv) > 4 and float(sys.argv[4]) > 0 else None
    sh, nsh = (int(sys.argv[5]), int(sys.argv[6])) if len(sys.argv) > 6 else (0, 1)
    pm = int(sys.argv[7]) if len(sys.argv) > 7 else 6
    if logfile:
        if pairs is None:
            pairs = [(pa, pb) for pa in port_list(nA) for pb in port_list(nB)]
            if nA == nB: pairs = [(pa, pb) for pa, pb in pairs if pa <= pb]
        resumable(nA, nB, G, tl, sh, nsh, pm, pairs[sh::nsh], logfile, pairs_file)
    else:
        search(nA, nB, G, tl, sh, nsh, pm, pairs=None if pairs is None else pairs[sh::nsh])
