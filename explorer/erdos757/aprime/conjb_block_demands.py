"""Hard 3-demand sets inside the ten known 14-point slack-0 blocks (DOORS.md section 16).

A demand is a point v ("t": the transversal must contain v) or a pair {u, v} not inside a block edge ("r": the
transversal must contain u or v). A set of demands is hard when no minimum transversal (size 6) of the block meets
all of them. Fact P says no set of at most two demands is hard. This script lists the hard 3-demand sets by type.
Result used in Lemma B0: no block has a hard set of type rrr (three pair demands)."""
import itertools, os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "slack"))
import blocks

for name, A in blocks.BLOCKS.items():
    A = sorted(A); idx = {x: i for i, x in enumerate(A)}
    E = [tuple(sorted((idx[a], idx[b], idx[c]))) for (a, b, c) in blocks.aps(A)]
    MT = [sum(1 << v for v in S) for S in itertools.combinations(range(14), 6) if all(set(S) & set(e) for e in E)]
    assert not any(all(set(S) & set(e) for e in E) for S in itertools.combinations(range(14), 5))
    pm = [sum(1 << k for k, T in enumerate(MT) if T >> v & 1) for v in range(14)]
    cov = {p for e in E for p in itertools.combinations(e, 2)}
    pairs = [p for p in itertools.combinations(range(14), 2) if p not in cov]
    dem = [('t', pm[v]) for v in range(14)] + [('r', pm[p[0]] | pm[p[1]]) for p in pairs]
    two = sum(1 for a, b in itertools.combinations(dem, 2) if a[1] & b[1] == 0)
    bad = {}
    for a, b, c in itertools.combinations(dem, 3):
        if a[1] & b[1] & c[1] == 0:
            key = ''.join(sorted(x[0] for x in (a, b, c)))
            bad[key] = bad.get(key, 0) + 1
    print(name, '| edges', len(E), '| min transversals', len(MT), '| hard 2-sets', two,
          '| hard 3-sets by type:', bad, '| rrr hard:', bad.get('rrr', 0))
