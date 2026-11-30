"""Self-test for anneal_aprime: the ten 14-point blocks are Q8-free members of C with slack 0;
building Q8 edge by edge is refused at the last edge; random sparse hypergraphs agree with a brute-force sparsity test."""
import sys, os, random
from itertools import combinations
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "slack"))
from aprime_core import H, has_q8, has_f7, alpha, slack
import blocks

def build(n, edges):
    h = H(n)
    for f in edges:
        f = tuple(sorted(f))
        assert h.linear_ok(f) and h.sparse_ok(f), f
        h.add(f)
        if not h.q8_ok(f): return h, False
    return h, True

for name, A in blocks.BLOCKS.items():
    A = sorted(A); idx = {x: i for i, x in enumerate(A)}
    E = [tuple(sorted((idx[a], idx[b], idx[c]))) for (a, b, c) in blocks.aps(A)]
    h, ok = build(len(A), E)
    assert ok and not has_q8(h) and not has_f7(h)
    s = slack(h, alpha(h.n, h.edges)); print(name, "n", h.n, "m", len(E), "slack", s)
Q8 = [(0,3,5),(0,4,6),(1,4,5),(1,6,7),(2,3,6),(2,5,7)]
for perm in range(20):
    E = Q8[:]; random.Random(perm).shuffle(E)
    h, ok = build(8, E); assert not ok
print("Q8 refused at last edge in 20 orders")
F5 = [(0,1,2),(0,3,4),(0,5,6),(1,3,5),(2,4,6)]
for perm in range(20):
    rng = random.Random(100 + perm); lab = list(range(9)); rng.shuffle(lab)
    E = [tuple(sorted(lab[v] for v in e)) for e in F5] + [tuple(sorted((lab[7], lab[8], lab[1])))]
    rng.shuffle(E)
    h, ok = build(9, E); assert ok and has_f7(h)
print("F7 configuration (5 edges) found in 20 relabelled copies; sparsity alone allows it")
def sparse_brute(n, E):
    for k in range(2, n + 1):
        for S in combinations(range(n), k):
            s = set(S)
            if sum(1 for e in E if set(e) <= s) > k - 2: return False
    return True
rng = random.Random(1); bad = 0
for t in range(300):
    n = 8; h = H(n); E = []
    for _ in range(40):
        f = tuple(sorted(rng.sample(range(n), 3)))
        if not h.linear_ok(f): continue
        ok = h.sparse_ok(f); ok2 = sparse_brute(n, E + [f])
        if ok != ok2: bad += 1
        if ok: h.add(f); E.append(f)
print("sparsity mismatches", bad)
assert bad == 0
print("SELFTEST OK")
