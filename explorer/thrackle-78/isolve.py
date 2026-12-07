#!/usr/bin/env python3
"""Independent thrackle SAT/CEGAR solver (written from scratch for the audit; shares no code with Xiang's repo).

Model (necessary conditions of a plane thrackle drawing):
  - each edge e=(a_e,b_e) is cut by its crossings with every non-adjacent edge, in some linear order (from a_e to b_e);
  - each crossing {e,f} has a local rotation: ccw order (e+, f+, e-, f-) [sign True] or (e+, f-, e-, f+) [sign False],
    where e+ points towards b_e;
  - each vertex has a cyclic order of incident edges;
  - the resulting map of the planarisation is connected and has Euler characteristic 2 (genus 0).
Restricting a plane thrackle to any edge subset S gives a plane map of S's planarisation (connected: any two
non-adjacent edges cross; components of S... we only use S whose planarisation is connected).
CEGAR: whenever a model's restriction to some small edge set S has genus > 0, add a clause forbidding that
(generalised) local configuration. Clauses are validated by exhaustive enumeration of completions.
"""
import itertools, sys, time, json, random, os
from pysat.solvers import Cadical195

def graph(spec):
    kind, rest = spec.split(":"); v = [int(x) for x in rest.split(",")]
    E = []
    def path(a, b, L, nxt):
        vs = [a] + list(range(nxt, nxt + L - 1)) + [b]
        for x, y in zip(vs, vs[1:]): E.append((x, y))
        return nxt + L - 1
    if kind == "cycle":
        k = v[0]; E = [(i, (i + 1) % k) for i in range(k)]; return k, E
    if kind == "theta":
        nxt = 2
        for L in v: nxt = path(0, 1, L, nxt)
        return nxt, E
    if kind == "db":   # p-cycle, q-cycle, s>=0 bridge length / s<0 shared path
        p, q, s = v
        if s < 0:
            k = -s; return graph(f"theta:{k},{p-k},{q-k}")
        nxt = path(0, 0, p, 1) if False else None
        # p-cycle through vertex 0
        vs = [0] + list(range(1, p)) + [0]
        for x, y in zip(vs, vs[1:]): E.append((x, y))
        nxt = p; root = 0
        if s > 0:
            vs = [0] + list(range(nxt, nxt + s)); nxt += s
            for x, y in zip(vs, vs[1:]): E.append((x, y))
            root = vs[-1]
        vs = [root] + list(range(nxt, nxt + q - 1)) + [root]; nxt += q - 1
        for x, y in zip(vs, vs[1:]): E.append((x, y))
        return nxt, E
    if kind == "edges":
        raise ValueError
    raise ValueError(spec)

def cyc_orders(items):
    items = list(items)
    if len(items) <= 2: return [tuple(items)]
    return [(items[0],) + p for p in itertools.permutations(items[1:])]

def canon_cyc(t):
    if not t: return t
    i = t.index(min(t)); return t[i:] + t[:i]

class Map:
    """Compute Euler characteristic of the planarisation restricted to edge subset S."""
    def __init__(self, n, E):
        self.n, self.E = n, E
        self.m = len(E)
        self.nonadj = {(e, f) for e in range(self.m) for f in range(self.m)
                       if e != f and not (set(E[e]) & set(E[f]))}

    def chi(self, S, order, sign, rot):
        """S: list of edges. order[e]: list of partner edges in S (along e from a to b).
        sign[(e,f)] e<f. rot[v]: cyclic tuple of S-edges at v. Returns (chi, connected)."""
        E = self.E
        # points: ('v',x) or ('x',e,f) ; darts identified as (point, edge, dir) dir=+1 towards b, -1 towards a
        theta = {}
        for e in S:
            a, b = E[e]
            pts = [('v', a)] + [('x', min(e, f), max(e, f)) for f in order[e]] + [('v', b)]
            for i in range(len(pts) - 1):
                d1 = (pts[i], e, +1); d2 = (pts[i + 1], e, -1)
                theta[d1] = d2; theta[d2] = d1
        sigma = {}
        for v, cyc in rot.items():
            if not cyc: continue
            ds = []
            for e in cyc:
                a, b = E[e]
                ds.append((('v', v), e, +1 if v == a else -1))
            for i in range(len(ds)): sigma[ds[i]] = ds[(i + 1) % len(ds)]
        nx = 0
        for e in S:
            for f in S:
                if e < f and (e, f) in self.nonadj:
                    nx += 1
                    p = ('x', e, f)
                    if sign[(e, f)]: ds = [(p, e, +1), (p, f, +1), (p, e, -1), (p, f, -1)]
                    else:            ds = [(p, e, +1), (p, f, -1), (p, e, -1), (p, f, +1)]
                    for i in range(4): sigma[ds[i]] = ds[(i + 1) % 4]
        assert set(sigma) == set(theta), "dart mismatch"
        seen = set(); F = 0
        for d in theta:
            if d in seen: continue
            F += 1; c = d
            while c not in seen:
                seen.add(c); c = sigma[theta[c]]
        verts = {d[0] for d in theta}
        V = len(verts); Ecount = len(theta) // 2
        # connectivity of the map
        adj = {}
        for d, d2 in theta.items(): adj.setdefault(d[0], set()).add(d2[0])
        start = next(iter(verts)); st = [start]; vis = {start}
        while st:
            x = st.pop()
            for y in adj[x]:
                if y not in vis: vis.add(y); st.append(y)
        return V - Ecount + F, len(vis) == V

class Solver:
    def __init__(self, n, E, maxk=5, seed=1):
        self.n, self.E, self.m = n, E, len(E)
        self.M = Map(n, E)
        self.partners = {e: sorted(f for f in range(self.m) if (e, f) in self.M.nonadj) for e in range(self.m)}
        self.nv = 0; self.clauses = []; self.s = Cadical195()
        self.ov = {}
        for e in range(self.m):
            for f, g in itertools.combinations(self.partners[e], 2):
                self.ov[(e, f, g)] = self.new()
        for e in range(self.m):
            for f, g, h in itertools.combinations(self.partners[e], 3):
                x, y, z = self.bef(e, f, g), self.bef(e, g, h), self.bef(e, f, h)
                self.add([-x, -y, z]); self.add([x, y, -z])
        self.sv = {(e, f): self.new() for e in range(self.m) for f in self.partners[e] if e < f}
        self.inc = {v: [e for e in range(self.m) if v in E[e]] for v in range(n)}
        self.rv = {}
        for v in range(n):
            if len(self.inc[v]) >= 3:
                opts = cyc_orders(self.inc[v])
                lits = []
                for o in opts:
                    x = self.new(); self.rv[(v, o)] = x; lits.append(x)
                self.add(lits)
                for x, y in itertools.combinations(lits, 2): self.add([-x, -y])
        self.maxk = maxk; self.ncuts = 0
        self.ntempl = 0
        self.rng = random.Random(seed)

    def add_path_templates(self, lengths=(4, 5)):
        """Exact local constraint for every path subgraph with 4 or 5 edges: the restriction must be one of the
        genus-0 configurations, enumerated directly on the actual labelled edges (no relabelling)."""
        adj = {v: [] for v in range(self.n)}
        for e, (a, b) in enumerate(self.E):
            adj[a].append((b, e)); adj[b].append((a, e))
        paths = set()
        def dfs(vs, es, L):
            if len(es) == L:
                paths.add(tuple(sorted(es))); return
            for w, e in adj[vs[-1]]:
                if w not in vs: dfs(vs + [w], es + [e], L)
        for L in lengths:
            for v in range(self.n): dfs([v], [], L)
        counts = {}
        for S in sorted(paths):
            S = list(S); Sset = set(S)
            # enumerate all configurations; collect literal-sets of the genus-0 ones
            per_edge = []
            for e in S:
                P = [f for f in self.partners[e] if f in Sset]
                per_edge.append([list(pp) for pp in itertools.permutations(P)])
            sign_keys = [(e, f) for e in S for f in S if e < f and (e, f) in self.M.nonadj]
            rot = {}
            for v in range(self.n):
                inS = tuple(e for e in self.inc[v] if e in Sset)
                if inS: rot[v] = inS
            assert all(len(c) <= 2 for c in rot.values())
            good = []
            for orders in itertools.product(*per_edge):
                o = {e: orders[i] for i, e in enumerate(S)}
                for sg in itertools.product((True, False), repeat=len(sign_keys)):
                    sgd = dict(zip(sign_keys, sg))
                    chi, conn = self.M.chi(S, o, sgd, rot)
                    if conn and chi == 2:
                        lits = []
                        for e in S:
                            pos = {f: i for i, f in enumerate(o[e])}
                            for f, g in itertools.combinations(sorted(o[e]), 2):
                                l = self.ov[(e, f, g)]; lits.append(l if pos[f] < pos[g] else -l)
                        for k in sign_keys:
                            lits.append(self.sv[k] if sgd[k] else -self.sv[k])
                        good.append(lits)
            counts[len(S)] = counts.get(len(S), set()) | {len(good)}
            sels = []
            for lits in good:
                x = self.new(); sels.append(x)
                for l in lits: self.add([-x, l])
            self.add(sels)
            self.ntempl += 1
        return counts

    def new(self):
        self.nv += 1; return self.nv
    def add(self, c):
        self.clauses.append(list(c)); self.s.add_clause(c)
    def bef(self, e, f, g):
        return self.ov[(e, f, g)] if f < g else -self.ov[(e, g, f)]

    def decode(self, model):
        val = set(l for l in model if l > 0)
        order = {}
        for e in range(self.m):
            P = self.partners[e]
            order[e] = sorted(P, key=lambda f: sum(1 for g in P if g != f and self.bef(e, g, f) in val or (g != f and -self.bef(e, g, f) not in val and self.bef(e, g, f) < 0 and -self.bef(e,g,f) not in val and False)))
            # recompute robustly: rank = number of g before f
            rank = {}
            for f in P:
                r = 0
                for g in P:
                    if g == f: continue
                    lit = self.bef(e, g, f)
                    if (lit > 0 and lit in val) or (lit < 0 and -lit not in val): r += 1
                rank[f] = r
            order[e] = sorted(P, key=lambda f: rank[f])
            assert sorted(rank.values()) == list(range(len(P))), "order not linear"
        sign = {k: (v in val) for k, v in self.sv.items()}
        rot = {}
        for v in range(self.n):
            if len(self.inc[v]) >= 3:
                ch = [o for o in cyc_orders(self.inc[v]) if self.rv[(v, o)] in val]
                assert len(ch) == 1; rot[v] = ch[0]
            else:
                rot[v] = tuple(self.inc[v])
        return order, sign, rot

    def restrict(self, S, order, sign, rot):
        Sset = set(S)
        o = {e: [f for f in order[e] if f in Sset] for e in S}
        sg = {k: v for k, v in sign.items() if k[0] in Sset and k[1] in Sset}
        r = {}
        for v in range(self.n):
            cyc = tuple(e for e in rot[v] if e in Sset)
            if cyc: r[v] = cyc
        return o, sg, r

    def bad(self, S, order, sign, rot):
        o, sg, r = self.restrict(S, order, sign, rot)
        chi, conn = self.M.chi(S, o, sg, r)
        if not conn: return False   # only use connected planarisations
        return chi != 2

    def literals(self, S, order, sign, rot):
        """Literals (true in current assignment) describing the restriction to S; rotation literals as groups."""
        Sset = set(S); lits = []
        for e in S:
            P = [f for f in self.partners[e] if f in Sset]
            pos = {f: i for i, f in enumerate(order[e])}
            for f, g in itertools.combinations(sorted(P), 2):
                l = self.ov[(e, f, g)]
                lits.append(('o', l if pos[f] < pos[g] else -l))
        for (e, f), v in sign.items():
            if e in Sset and f in Sset:
                l = self.sv[(e, f)]; lits.append(('s', l if v else -l))
        for v in range(self.n):
            inS = [e for e in self.inc[v] if e in Sset]
            if len(self.inc[v]) >= 3 and len(inS) >= 3:
                cur = canon_cyc(tuple(e for e in rot[v] if e in Sset))
                lits.append(('r', v, cur))
        return lits

    def clause_of(self, lits):
        cl = []
        for L in lits:
            if L[0] in 'os': cl.append(-L[1])
            else:
                _, v, cur = L
                # forbid every full rotation at v whose restriction equals cur
                Sset = set(cur)
                for o in cyc_orders(self.inc[v]):
                    if canon_cyc(tuple(e for e in o if e in Sset)) == cur:
                        cl.append(-self.rv[(v, o)])
        return cl

    def all_bad(self, S, fixed, free):
        """Check every completion of the 'free' literals (consistent: linear orders) is bad."""
        Sset = set(S)
        # variables: orders for e in S over S-partners, signs, rotations at deg>=3 vertices with >=3 S-edges
        fixed_o = {L[1] for L in fixed if L[0] == 'o'}; fixed_s = {L[1] for L in fixed if L[0] == 's'}
        fixed_r = {L[1]: L[2] for L in fixed if L[0] == 'r'}
        # enumerate orders per edge
        per_edge = []
        for e in S:
            P = [f for f in self.partners[e] if f in Sset]
            cands = []
            for perm in itertools.permutations(P):
                pos = {f: i for i, f in enumerate(perm)}
                ok = True
                for f, g in itertools.combinations(sorted(P), 2):
                    l = self.ov[(e, f, g)]
                    val = l if pos[f] < pos[g] else -l
                    if -val in fixed_o: ok = False; break
                if ok: cands.append(list(perm))
            per_edge.append(cands)
        sign_keys = [(e, f) for e in S for f in S if e < f and (e, f) in self.M.nonadj]
        sign_opts = []
        for k in sign_keys:
            l = self.sv[k]
            if l in fixed_s: sign_opts.append([True])
            elif -l in fixed_s: sign_opts.append([False])
            else: sign_opts.append([True, False])
        rot_vs = []; rot_opts = []
        base_rot = {}
        for v in range(self.n):
            inS = [e for e in self.inc[v] if e in Sset]
            if not inS: continue
            if len(inS) >= 3:
                rot_vs.append(v)
                rot_opts.append([fixed_r[v]] if v in fixed_r else cyc_orders(inS))
            else:
                base_rot[v] = tuple(inS)
        for orders in itertools.product(*per_edge):
            o = {e: orders[i] for i, e in enumerate(S)}
            for sg in itertools.product(*sign_opts):
                sgd = dict(zip(sign_keys, sg))
                for rs in itertools.product(*rot_opts):
                    r = dict(base_rot); r.update(dict(zip(rot_vs, rs)))
                    chi, conn = self.M.chi(S, o, sgd, r)
                    if conn and chi == 2: return False
        return True

    def shrink(self, S, lits):
        lits = list(lits); self.rng.shuffle(lits)
        i = 0
        while i < len(lits):
            trial = lits[:i] + lits[i + 1:]
            free = [lits[i]]
            if self.all_bad(S, trial, free): lits = trial
            else: i += 1
        return lits

    def find_cuts(self, model, limit=int(__import__("os").environ.get("CUTLIM", "64"))):
        order, sign, rot = self.decode(model)
        cuts = []
        for k in range(2, self.maxk + 1):
            subs = list(itertools.combinations(range(self.m), k))
            self.rng.shuffle(subs)
            for S in subs:
                if self.bad(S, order, sign, rot):
                    lits = self.literals(S, order, sign, rot)
                    lits = self.shrink(S, lits)
                    cuts.append(self.clause_of(lits))
                    if len(cuts) >= limit: return cuts, (order, sign, rot)
            if cuts: return cuts, (order, sign, rot)
        return cuts, (order, sign, rot)

    def run(self, tlimit=3600, verbose=True, proof=None):
        t0 = time.time(); it = 0
        while True:
            it += 1
            if not self.s.solve():
                return "UNSAT", it
            model = self.s.get_model()
            order, sign, rot = self.decode(model)
            chi, conn = self.M.chi(list(range(self.m)), order, sign, rot)
            if chi == 2 and conn:
                return "SAT", (order, sign, rot)
            cuts, _ = self.find_cuts(model)
            if not cuts:
                save = self.maxk
                for k in (save + 1, save + 2):
                    self.maxk = k
                    cuts, _ = self.find_cuts(model, limit=8)
                    if cuts: break
                self.maxk = save
                self.escalations = getattr(self, 'escalations', 0) + 1
            if not cuts:
                # block the whole assignment (sound: the full map has genus > 0)
                lits = self.literals(list(range(self.m)), order, sign, rot)
                cuts = [self.clause_of(lits)]
                self.fullcuts = getattr(self, 'fullcuts', 0) + 1
            for c in cuts: self.add(c)
            self.ncuts += len(cuts)
            if verbose and it % 20 == 0:
                print(f"  it {it} cuts {self.ncuts} t={time.time()-t0:.0f}s", flush=True)
            if time.time() - t0 > tlimit: return "TIMEOUT", it

if __name__ == "__main__":
    spec = sys.argv[1]; maxk = int(sys.argv[2]) if len(sys.argv) > 2 else 5
    tl = float(sys.argv[3]) if len(sys.argv) > 3 else 3600
    n, E = graph(spec)
    S = Solver(n, E, maxk=maxk)
    cube = int(sys.argv[4]) if len(sys.argv) > 4 else -1
    if len(sys.argv) > 5 and sys.argv[5] == "T":
        tc = S.add_path_templates(); print("templates", S.ntempl, {k: sorted(v) for k, v in tc.items()}, flush=True)
    if cube >= 0:
        import itertools as _it
        vs = [v for v in range(n) if len(S.inc[v]) >= 3]
        combos = list(_it.product(*[cyc_orders(S.inc[v]) for v in vs]))
        assert cube < len(combos), f"{len(combos)} cubes"
        for v, o in zip(vs, combos[cube]): S.add([S.rv[(v, o)]])
        spec = spec + f"#cube{cube}of{len(combos)}"
    t0 = time.time()
    res, info = S.run(tlimit=tl)
    print(json.dumps({"spec": spec, "n": n, "m": len(E), "result": res,
                      "iters": info if isinstance(info, int) else None, "cuts": S.ncuts,
                      "clauses": len(S.clauses), "esc": getattr(S, 'escalations', 0), "full": getattr(S, 'fullcuts', 0), "secs": round(time.time() - t0, 1)}), flush=True)
    if res == "UNSAT":
        os.makedirs("out", exist_ok=True)
        with open(f"out/{spec.replace(':','_').replace(',','_').replace('#','_')}.cnf", "w") as fh:
            fh.write(f"p cnf {S.nv} {len(S.clauses)}\n")
            for c in S.clauses: fh.write(" ".join(map(str, c)) + " 0\n")
