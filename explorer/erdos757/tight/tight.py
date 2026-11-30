"""Abstract vs real near-tight structures for Erdős #757 (rule A: 9τ ≤ 3n + m).

For each cell (n, m, τ) with A-slack 3n + m − 9τ small, take every abstract class in C (linear, F7-free,
e(S) ≤ |S| − 2, connected; enumerated by ../cell25/engine.py, complete because I11 holds for n ≤ 30) and decide:
  REAL        realisable as the exact progression hypergraph of a real (4,5)-set (induced test: no extra AP allowed);
  MONO-BAD    not even 'monotonically' realisable: every middle choice forces a collision, a 4-point sum
              x_a + x_d = x_b + x_c, or an extra AP sharing two points with an edge. Such failures persist when edges
              are ADDED, so the configuration is forbidden as a (not necessarily induced) sub-hypergraph of the AP
              hypergraph of ANY (4,5)-set;
  INDUCED-BAD monotonically realisable, but every realisation forces an extra AP (forbidden only as an induced piece).
MONO-BAD classes are shrunk by edge deletion (dropping isolated points) to edge-minimal MONO-BAD configurations; INDUCED-BAD
ones by vertex deletion to vertex-minimal non-realisable induced pieces. Minimal configurations are deduplicated up to
isomorphism. Coincidences are found mod p and confirmed by exact rational row-space tests (realise_saturated.py).
Usage: CELLS=<cells dir> python3 tight.py n,m,t[,D] ...   (default D = 4)"""
import sys, os, random, itertools, json
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "cell25")); sys.path.insert(0, os.path.join(HERE, "..", "census"))
import engine
from realise_saturated import generic_modp, P
from realise import in_rowspace, rowvec
import networkx as nx
from networkx.algorithms import isomorphism as iso

def relabel(edges):
    vs = sorted({v for e in edges for v in e}); ix = {v: i for i, v in enumerate(vs)}
    return len(vs), [tuple(sorted(ix[v] for v in e)) for e in edges]

def bad(n, eqs, edges, mono, rng):
    x = generic_modp(n, eqs, rng); inv2 = pow(2, P - 2, P); pos = {}
    for v in range(n):
        if x[v] in pos and in_rowspace(n, eqs, rowvec(n, (v,), (pos[x[v]],))): return ("collision", pos[x[v]], v)
        pos.setdefault(x[v], v)
    es = set(edges); mid = {tuple(sorted((a, b, c))): b for a, b, c in eqs}
    for u, w in itertools.combinations(range(n), 2):
        v = pos.get((x[u] + x[w]) * inv2 % P)
        if v is None or v in (u, w): continue
        e = tuple(sorted((u, v, w)))
        if e in es and mid.get(e, v) == v: continue
        if mono and e not in es and not any(len(set(e) & set(f)) >= 2 for f in es): continue
        if in_rowspace(n, eqs, rowvec(n, (u, w), (v, v))): return ("ap", u, v, w)
    sums = {}
    for a, d in itertools.combinations(range(n), 2):
        s = (x[a] + x[d]) % P
        for b, c in sums.get(s, []):
            if len({a, b, c, d}) == 4 and in_rowspace(n, eqs, rowvec(n, (a, d), (b, c))): return ("sum", a, d, b, c)
        sums.setdefault(s, []).append((a, d))
    return None

def realisable(n, edges, mono=False):
    """Return a list of oriented equations (a, b, c) (b = middle) that survives, or None."""
    edges = [tuple(sorted(e)) for e in edges]
    if not edges: return []
    rng = random.Random(1); order = [edges[0]]; rest = edges[1:]
    while rest:
        seen = {v for e in order for v in e}; rest.sort(key=lambda e: -len(seen & set(e))); order.append(rest.pop(0))
    def rec(i, eqs, used):
        if i and bad(n, eqs, edges, mono, rng): return None
        if i == len(order): return eqs
        e = order[i]
        for b in e:
            if b in used: continue
            a, c = [v for v in e if v != b]
            r = rec(i + 1, eqs + [(a, b, c)], used | {b})
            if r is not None: return r
        return None
    return rec(0, [], frozenset())

def inc_graph(edges):
    G = nx.Graph()
    for i, e in enumerate(edges):
        G.add_node(("e", i), t=1)
        for v in e: G.add_node(("v", v), t=0); G.add_edge(("e", i), ("v", v))
    return G

NM = iso.categorical_node_match("t", None)
def isomorphic(A, B): return len(A) == len(B) and nx.is_isomorphic(inc_graph(A), inc_graph(B), node_match=NM)
def contains(host, pat):
    return iso.GraphMatcher(inc_graph(host), inc_graph(pat), node_match=NM).subgraph_is_monomorphic()
def contains_induced(host, pat):
    # pat as an induced sub-hypergraph: some vertex subset of host induces exactly pat
    npat = len({v for e in pat for v in e}); H = [tuple(e) for e in host]
    hv = sorted({v for e in H for v in e})
    GM = iso.GraphMatcher(inc_graph(H), inc_graph(pat), node_match=NM)
    for mp in GM.subgraph_monomorphisms_iter():
        S = {h[1] for h, p in mp.items() if h[0] == "v"}
        if sum(1 for e in H if set(e) <= S) == len(pat): return True
    return False

def shrink_mono(edges, rng):
    E = list(edges); changed = True
    while changed:
        changed = False; idx = list(range(len(E))); rng.shuffle(idx)
        for i in idx:
            F = E[:i] + E[i + 1:]; n, Fr = relabel(F)
            if F and realisable(n, Fr, mono=True) is None: E = F; changed = True; break
    return relabel(E)

def shrink_induced(edges, rng):
    E = list(edges); changed = True
    while changed:
        changed = False; vs = sorted({v for e in E for v in e}); rng.shuffle(vs)
        for v in vs:
            F = [e for e in E if v not in e]; n, Fr = relabel(F)
            if F and realisable(n, Fr) is None: E = F; changed = True; break
    return relabel(E)

Q8 = [(0, 3, 5), (0, 4, 6), (1, 4, 5), (1, 6, 7), (2, 3, 6), (2, 5, 7)]

if __name__ == "__main__":
    engine.CELLS = os.environ.get("CELLS", engine.CELLS)
    minimal = {"mono": [], "induced": []}
    KNOWN = os.environ.get("KNOWN")  # file of "MIN Mj n .. m .. isQ8 .. a.b.c ..." lines: classes containing one are MONO-BAD at once
    if KNOWN:
        for l in open(KNOWN):
            if l.startswith("MIN M"): minimal["mono"].append([tuple(int(x) for x in t.split(".")) for t in l.split()[8:]])
    for arg in sys.argv[1:]:
        p = [int(v) for v in arg.split(",")]; n, m, t = p[:3]; D = p[3] if len(p) > 3 else 4
        classes = engine.cell(n, m, t, D)
        cnt = {"REAL": 0, "MONO-BAD": 0, "INDUCED-BAD": 0}; withq8 = 0
        SH = os.environ.get("SHARD")  # "i/k": only classes with index = i mod k
        for k, E in enumerate(classes):
            if SH and k % int(SH.split("/")[1]) != int(SH.split("/")[0]): continue
            E = [tuple(sorted(e)) for e in E]
            if realisable(n, E) is not None:  # fast path; a realisable class contains no certified configuration
                cnt["REAL"] += 1
                print("CLASS", (n, m, t), k, "REAL", "-", "", " ".join("%d.%d.%d" % e for e in E), flush=True); continue
            hit = next((j for j, X in enumerate(minimal["mono"]) if contains(E, X)), None)
            if hit is not None:
                cnt["MONO-BAD"] += 1; q8 = contains(E, Q8); withq8 += q8
                print("CLASS", (n, m, t), k, "MONO-BAD", "Q8" if q8 else "-", "contains:M%d" % hit,
                      " ".join("%d.%d.%d" % e for e in E), flush=True); continue
            if realisable(n, E) is not None: verdict = "REAL"
            elif realisable(n, E, mono=True) is None: verdict = "MONO-BAD"
            else: verdict = "INDUCED-BAD"
            cnt[verdict] += 1; q8 = contains(E, Q8); withq8 += q8
            mins = []
            if verdict != "REAL":
                kind = "mono" if verdict == "MONO-BAD" else "induced"
                for seed in range(3):
                    nn, M = (shrink_mono if kind == "mono" else shrink_induced)(E, random.Random(seed))
                    j = next((j for j, X in enumerate(minimal[kind]) if isomorphic(X, M)), None)
                    if j is None: minimal[kind].append(M); j = len(minimal[kind]) - 1
                    mins.append("%s%d" % (kind[0].upper(), j))
            print("CLASS", (n, m, t), k, verdict, "Q8" if q8 else "-", " ".join(sorted(set(mins))),
                  " ".join("%d.%d.%d" % e for e in E), flush=True)
        print("CELL", (n, m, t, D), len(classes), cnt, "containQ8", withq8, flush=True)
    for kind in ("mono", "induced"):
        for j, M in enumerate(minimal[kind]):
            nn, _ = relabel(M)
            print("MIN", "%s%d" % (kind[0].upper(), j), "n", nn, "m", len(M), "isQ8", isomorphic(M, Q8),
                  " ".join("%d.%d.%d" % e for e in M), flush=True)
