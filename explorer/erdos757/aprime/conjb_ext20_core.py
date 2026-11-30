"""Shared helper: all maximum independent sets of a 3-graph."""


def max_indep_sets(n, E, a):
    """All independent sets of size a (no edge fully inside), by branching."""
    inc = [[e for e in E if v in e] for v in range(n)]; out = []
    def rec(v, S, Sset):
        if len(S) == a: out.append(frozenset(S)); return
        if len(S) + (n - v) < a: return
        if all(not (set(e) - {v}) <= Sset for e in inc[v]):
            Sset.add(v); S.append(v); rec(v + 1, S, Sset); S.pop(); Sset.discard(v)
        rec(v + 1, S, Sset)
    rec(0, [], set()); return out
