"""Dry run: every cell key that engine.cell(n,m,t,D) visits, in dependency order, without computing anything.
Usage: python3 tree.py n m t D"""
import sys, math, engine
def visit(key, seen, order):
    if key in seen: return
    seen.add(key); n, m, t, D = key
    if (n, m, t) == (1, 0, 0) or engine.guard_empty(n, m, t, D): return
    for d in range(max(1, math.ceil(3 * m / n)), D + 1):
        for tp in (t - 1, t):
            Sp = 3 * (n - 1) + 2 * (m - d) - 11 * tp
            if Sp < 0 or tp < 0: continue
            for dec in engine.decompositions(n - 1, m - d, Sp):
                for typ in sorted(set(dec)): visit((typ[0], typ[1], typ[2], d), seen, order)
    order.append(key)
if __name__ == "__main__":
    seen, order = set(), []
    visit(tuple(map(int, sys.argv[1:5])), seen, order)
    for k in order: print("CELL", k, "slack", engine.slack(*k[:3]))
    print("TOTAL", len(order))
