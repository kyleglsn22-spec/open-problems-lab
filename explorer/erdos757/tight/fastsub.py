"""Fast test: does hypergraph `host` contain `pat` as a (not necessarily induced) sub-hypergraph? Backtracking over
pattern edges (each consecutive edge shares a vertex with an earlier one where possible), all 6 vertex orders per host edge,
injective vertex map. Cross-checked against networkx monomorphism in the self-test."""
import itertools

def _order(pat):
    pat = [tuple(e) for e in pat]; order = [pat[0]]; rest = pat[1:]
    while rest:
        seen = {v for e in order for v in e}
        rest.sort(key=lambda e: -len(seen & set(e))); order.append(rest.pop(0))
    return order

def contains_fast(host, pat):
    H = [tuple(e) for e in host]; P = _order(pat)
    inc = {}
    for e in H:
        for v in e: inc.setdefault(v, []).append(e)
    def rec(i, mp, used, usedE):
        if i == len(P): return True
        pe = P[i]; anchor = next((v for v in pe if v in mp), None)
        cands = inc.get(mp[anchor], []) if anchor is not None else H
        for he in cands:
            if he in usedE: continue
            for perm in itertools.permutations(he):
                ok = True; new = []
                for pv, hv in zip(pe, perm):
                    if pv in mp:
                        if mp[pv] != hv: ok = False; break
                    elif hv in used: ok = False; break
                    else: new.append((pv, hv))
                if not ok: continue
                # a pattern vertex may appear twice in new only if consistent; edges have distinct vertices so fine
                for pv, hv in new: mp[pv] = hv; used.add(hv)
                usedE.add(he)
                if rec(i + 1, mp, used, usedE): return True
                usedE.discard(he)
                for pv, hv in new: del mp[pv]; used.discard(hv)
        return False
    return rec(0, {}, set(), set())

if __name__ == "__main__":
    import sys, random, os, gzip
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from tight import contains, Q8
    n = 0
    for l in gzip.open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "results/near_tight_classes.log.gz"), "rt"):
        if not l.startswith("CLASS"): continue
        E = [tuple(int(x) for x in t.split(".")) for t in l.split(")", 1)[1].split() if t.count(".") == 2]
        assert contains_fast(E, Q8) == contains(E, Q8), l; n += 1
        if n >= 3000: break
    print("selftest OK on", n, "classes")
