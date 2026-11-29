"""Erdős #757, task T2: census of ORDERED ABSTRACT progression structures that violate Conjecture A
(9 tau <= 3n + m) or B (11 tau <= 3n + 2m).

An ordered abstract structure on n points is a set of triples (a, b, c), a < b < c, read as "x_a + x_c = 2 x_b"
for points x_0 < x_1 < ... < x_{n-1}. Base rules (all forced in any real (4,5)-set):
  R1 middle between the ends (built in: b is the middle label),
  R2 each point is the middle of at most one triple,
  R3 linear: two triples share at most one point,
  R4 (optional, --mono) midpoint monotonicity: a <= a', c <= c', (a,c) != (a',c')  =>  b < b'
     (the smallest order lemma; it is itself found by the order census, see orderlemmas.py),
  R5 (optional, --f7free) no copy of F7 = AG(2,3) minus two points (Henning-Yeo's excluded graph),
  plus any extra forbidden patterns loaded with --forbid FILE (ordered patterns, forbidden in every
  order-preserving position).
tau = fewest points meeting every triple = n - (largest independent set).

Search: CaDiCaL over edge variables; the condition tau >= t and F7-freeness are added lazily (each model is checked
exactly, and a violated condition adds a clause). Every abstract solution is then classified exactly over the
rationals (realise.py): order-feasible?  forced extra coincidence?  If neither, the structure is REALISABLE as a
(4,5)-set with exactly these progressions, which would refute the conjecture: the script prints HIT.

Usage:
  python3 census.py selftest
  python3 census.py cell n m t [--mono] [--f7free] [--forbid FILE] [--all] [--json OUT] [--tlim S]
       n points, exactly m triples, tau >= t.  --all enumerates every solution (one per reflection pair).
  python3 census.py sweep nmax [A|B] [flags]   every cell violating A (or B) with n <= nmax
"""
import itertools, json, sys, time, random
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

VERSION = "census.py v1 (2026-11-29)"
F7L = [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5), (2, 4, 6)]


# ---------------------------------------------------------------- hypergraph helpers
def max_indep(n, edges):
    """Largest independent set (no triple inside), exact branch and bound on bitmasks. Returns a bitmask."""
    emask = [0] * n  # for each vertex, list of pair-masks completing a triple
    pairs = [[] for _ in range(n)]
    for (a, b, c) in edges:
        pairs[a].append((1 << b) | (1 << c)); pairs[b].append((1 << a) | (1 << c)); pairs[c].append((1 << a) | (1 << b))
    best = [0, 0]  # size, mask

    def rec(i, chosen, size):
        if size + (n - i) <= best[0]: return
        if i == n:
            best[0], best[1] = size, chosen; return
        ok = all((chosen & pm) != pm for pm in pairs[i])
        if ok: rec(i + 1, chosen | (1 << i), size + 1)
        rec(i + 1, chosen, size)
    rec(0, 0, 0)
    return best[1]


def tau(n, edges):
    return n - bin(max_indep(n, edges)).count("1")


def find_f7(edges):
    """Return the 5 triples of some copy of F7 inside `edges`, or None."""
    E = set(frozenset(e) for e in edges)
    inc = {}
    for e in edges:
        for v in e: inc.setdefault(v, []).append(e)
    for c, L in inc.items():
        if len(L) < 3: continue
        for s1, s2, s3 in itertools.combinations(L, 3):
            sp = [tuple(v for v in s if v != c) for s in (s1, s2, s3)]
            for choice in itertools.product((0, 1), repeat=3):
                f1 = frozenset(sp[k][choice[k]] for k in range(3))
                f2 = frozenset(sp[k][1 - choice[k]] for k in range(3))
                if f1 in E and f2 in E:
                    return [s1, s2, s3, tuple(sorted(f1)), tuple(sorted(f2))]
    return None


def canon(n, edges):
    """Canonical form under reflection x -> -x (labels i -> n-1-i)."""
    A = tuple(sorted(edges))
    B = tuple(sorted(tuple(sorted(n - 1 - v for v in e)) for e in edges))
    return min(A, B)


def lifts(n, pattern):
    """All order-preserving placements of an ordered pattern (list of triples) into labels 0..n-1."""
    V = sorted({v for e in pattern for v in e}); pos = {v: i for i, v in enumerate(V)}
    for W in itertools.combinations(range(n), len(V)):
        yield [tuple(W[pos[v]] for v in e) for e in pattern]


# ---------------------------------------------------------------- the solver
class Cell:
    def __init__(self, n, m, t, mono=False, f7free=False, forbid=(), mexact=True):
        self.n, self.m, self.t = n, m, t
        self.f7free = f7free
        pool = IDPool(); self.E = E = {}
        for a in range(n):
            for b in range(a + 1, n):
                for c in range(b + 1, n): E[(a, b, c)] = pool.id(("e", a, b, c))
        self.inv = {v: k for k, v in E.items()}
        s = self.s = Cadical153()
        for b in range(n):  # R2
            L = [E[(a, b, c)] for a in range(b) for c in range(b + 1, n)]
            s.append_formula(CardEnc.atmost(L, bound=1, vpool=pool, encoding=EncType.seqcounter).clauses)
        for u in range(n):  # R3
            for v in range(u + 1, n):
                L = [E[tuple(sorted((u, v, w)))] for w in range(n) if w not in (u, v)]
                s.append_formula(CardEnc.atmost(L, bound=1, vpool=pool, encoding=EncType.seqcounter).clauses)
        if mono:  # R4
            keys = list(E)
            for (a, b, c) in keys:
                for (a2, b2, c2) in keys:
                    if (a, b, c) < (a2, b2, c2) and a <= a2 and c <= c2 and (a, c) != (a2, c2) and not b < b2:
                        s.add_clause([-E[(a, b, c)], -E[(a2, b2, c2)]])
                    if (a, b, c) < (a2, b2, c2) and a2 <= a and c2 <= c and (a, c) != (a2, c2) and not b2 < b:
                        s.add_clause([-E[(a, b, c)], -E[(a2, b2, c2)]])
        for pat in forbid:
            for p in lifts(n, pat): s.add_clause([-E[e] for e in p])
        lits = list(E.values())
        enc = CardEnc.equals if mexact else CardEnc.atmost
        s.append_formula(enc(lits, bound=m, vpool=pool, encoding=EncType.seqcounter).clauses)
        # cheap eager part of tau >= t: every (n-t+1)-set of consecutive labels... (lazy handles the rest)
        self.k = n - t + 1  # every k-set must contain a triple
        self.ncuts = 0

    def model_edges(self):
        return sorted(self.inv[v] for v in self.s.get_model() if v in self.inv)

    def next(self, tlim=None, t0=None):
        """Next abstract solution satisfying all lazy conditions, or None if exhausted."""
        n, E, s = self.n, self.E, self.s
        while True:
            if tlim is not None and time.time() - t0 > tlim: return "TIMEOUT"
            if not s.solve(): return None
            edges = self.model_edges()
            I = max_indep(n, edges)
            Iv = [v for v in range(n) if I >> v & 1]
            if len(Iv) >= self.k:
                # add cuts: several k-subsets of the independent set must contain a triple
                subs = list(itertools.combinations(Iv, self.k))
                random.Random(len(subs) + self.ncuts).shuffle(subs)
                for S in subs[:8]:
                    s.add_clause([E[e] for e in itertools.combinations(S, 3)])
                self.ncuts += 1; continue
            if self.f7free:
                f = find_f7(edges)
                if f is not None:
                    s.add_clause([-E[e] for e in f]); self.ncuts += 1; continue
            return edges

    def block(self, edges):
        n = self.n
        self.s.add_clause([-self.E[e] for e in edges])
        r = [tuple(sorted(n - 1 - v for v in e)) for e in edges]
        if sorted(r) != sorted(edges): self.s.add_clause([-self.E[e] for e in r])


def cells(nmax, which="A", nmin=3):
    """Cells (n, m, t) with m <= n-2 and t minimal violating the inequality (larger t is implied)."""
    out = []
    for n in range(nmin, nmax + 1):
        for m in range(0, n - 1):
            for t in range(1, n):
                lhs = 9 * t if which == "A" else 11 * t
                rhs = 3 * n + m if which == "A" else 3 * n + 2 * m
                if lhs > rhs:
                    out.append((n, m, t)); break
    return out


def run_cell(n, m, t, mono, f7free, forbid, enum_all, tlim, out_list):
    from realise import classify
    t0 = time.time(); c = Cell(n, m, t, mono, f7free, forbid)
    count = 0; status = "UNSAT"
    while True:
        r = c.next(tlim, t0)
        if r == "TIMEOUT": status = "TIMEOUT"; break
        if r is None: break
        edges = r; count += 1; status = "SAT"
        cl = classify(n, edges)
        rec = {"n": n, "m": m, "tau": tau(n, edges), "edges": [list(e) for e in canon(n, edges)], "class": cl}
        out_list.append(rec)
        if cl["verdict"] == "REALISABLE": print("HIT", json.dumps(rec), flush=True)
        if not enum_all: break
        c.block(edges)
    return status, count, c.ncuts, time.time() - t0


def main(argv):
    if argv[0] == "selftest":
        return selftest()
    flags = {"--mono": False, "--f7free": False, "--all": False}
    forbid = []; jout = None; tlim = None; pos = []
    i = 0
    while i < len(argv):
        a = argv[i]
        if a in flags: flags[a] = True
        elif a == "--forbid": forbid += [[tuple(e) for e in p] for p in json.load(open(argv[i + 1]))]; i += 1
        elif a == "--json": jout = argv[i + 1]; i += 1
        elif a == "--tlim": tlim = float(argv[i + 1]); i += 1
        else: pos.append(a)
        i += 1
    print(VERSION, "args:", " ".join(argv), flush=True)
    recs = []
    if pos[0] == "cell":
        n, m, t = map(int, pos[1:4]); todo = [(n, m, t)]
    else:
        todo = cells(int(pos[1]), pos[2] if len(pos) > 2 else "A", int(pos[3]) if len(pos) > 3 else 3)
    for (n, m, t) in todo:
        st, cnt, cuts, dt = run_cell(n, m, t, flags["--mono"], flags["--f7free"], forbid, flags["--all"], tlim, recs)
        print(f"cell n={n} m={m} tau>={t}: {st} solutions={cnt} cuts={cuts} time={dt:.1f}s", flush=True)
    if jout: json.dump({"version": VERSION, "args": argv, "records": recs}, open(jout, "w"), indent=0)


def selftest():
    # F7 placed in order is found and tau(F7) = 3
    f7 = [tuple(sorted(e)) for e in F7L]
    assert tau(7, f7) == 3 and find_f7(f7) is not None
    # the 14-point record set {0,136,...}: tau 6, 12 progressions
    A = [0, 136, 200, 243, 246, 249, 272, 286, 298, 323, 400, 528, 596, 1056]
    ed = [(i, j, k) for i in range(14) for j in range(i + 1, 14) for k in range(j + 1, 14) if A[i] + A[k] == 2 * A[j]]
    assert len(ed) == 12 and tau(14, ed) == 6
    from realise import classify
    assert classify(14, ed)["verdict"] == "REALISABLE"
    # abstract (7,5,3) cell: F7 orderings exist without F7-freeness, none with it
    recs = []
    st, cnt, _, _ = run_cell(7, 5, 3, True, False, [], True, None, recs)
    assert st == "SAT" and all(find_f7([tuple(e) for e in r["edges"]]) for r in recs)
    st2, _, _, _ = run_cell(7, 5, 3, True, True, [], True, None, [])
    assert st2 == "UNSAT"
    print(f"SELFTEST PASS {VERSION}: F7 has {cnt} monotone orderings (up to reflection), all non-realisable: "
          f"{sorted(set(r['class']['verdict'] for r in recs))}")


if __name__ == "__main__":
    main(sys.argv[1:])
