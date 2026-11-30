"""Independent checker for the certificates in certs/*.json (uses only integer arithmetic).
For every configuration and every one of the 3^m middle choices: either two edges share a middle, or the file has an
entry for exactly that middle list whose integer multipliers combine the chosen equations x_a + x_c - 2 x_b into
scale * (forbidden relation), where the relation is a collision x_p = x_q, a 4-point sum x_a + x_d = x_b + x_c on
four distinct points, or x_u + x_w = 2 x_v for a non-edge triple sharing two points with an edge.
Usage: python3 verify_certs.py certs/*.json"""
import sys, json, itertools
bad = 0
for f in sys.argv[1:]:
    C = json.load(open(f)); E = [tuple(e) for e in C["edges"]]; N = 1 + max(max(e) for e in E)
    Es = {tuple(sorted(e)) for e in E}
    table = {tuple(r["middles"]): r for r in C["cases"]}; seen = 0; counts = {}
    for mids in itertools.product(*E):
        if len(set(mids)) < len(mids): counts["same_middle"] = counts.get("same_middle", 0) + 1; continue
        r = table.get(tuple(mids)); assert r is not None, (f, mids); seen += 1
        plus, minus = r["relation"]; k = r["kill"]
        if k == "collision": assert len(plus) == len(minus) == 1 and plus[0] != minus[0]
        elif k == "sum": assert len(set(plus) | set(minus)) == 4
        elif k == "linear_ap":
            t = tuple(sorted((plus[0], plus[1], minus[0]))); assert minus[0] == minus[1] and len(set(t)) == 3
            assert t not in Es and any(len(set(t) & set(e)) >= 2 for e in Es)
        else: raise AssertionError((f, r))
        tot = [0] * N
        for lam, e, b in zip(r["multipliers"], E, mids):
            a, c = [v for v in e if v != b]; tot[a] += lam; tot[c] += lam; tot[b] -= 2 * lam
        want = [0] * N
        for v in plus: want[v] += r["scale"]
        for v in minus: want[v] -= r["scale"]
        assert r["scale"] != 0 and tot == want, (f, r)
        counts[k] = counts.get(k, 0) + 1
    assert seen == len(table), f
    print("OK", C["name"], "edges", len(E), "choices", 3 ** len(E), counts)
