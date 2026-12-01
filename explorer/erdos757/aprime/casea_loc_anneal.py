"""Notes 757-HC1 (CASEA.md): adversarial annealing for conjecture LOC(1,1).
Searches near-cubic F7/Q8-free linear circuits on n points (moves and tests from conjb_caseA_anneal.py), MINIMISING
the worst value of a lexicographic (val, |I|) local optimum under add/remove/swap of one point (exhaustive over all
independent sets I, via casea_loc.check), with the optimum val as a secondary objective (lower = harder circuit).
Prints COUNTEREXAMPLE if a circuit with a bad local optimum is found.
usage: python3 casea_loc_anneal.py n steps seed
"""
import sys, random, os
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from conjb_caseA_anneal import random_start, ok
from casea_loc import setup, val, indep_sets


def worst(n, E):
    k = (n - 2) // 9; deg, adj, D3 = setup(n, E); S = indep_sets(D3, adj); V = {I: val(E, set(I)) for I in S}
    w = 10 ** 9; c = 0
    for I, v in V.items():
        nb = [I - {x} for x in I] + [I | {y} for y in D3 if y not in I and not (adj[y] & I)]
        nb += [(I - {x}) | {y} for x in I for y in D3 if y not in I and not (adj[y] & (I - {x}))]
        if all((V[J], len(J)) <= (v, len(I)) for J in nb):
            if v < w: w, c = v, 1
            elif v == w: c += 1
    return w - (k + 1), c, max(V.values()) - (k + 1)


def main():
    n, steps, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); rng = random.Random(seed)
    E = None
    while E is None: E = random_start(n, rng)
    cur = worst(n, E); best = cur; T = 1.0
    print("start", cur, flush=True)
    for step in range(steps):
        i, j = rng.sample(range(len(E)), 2); a = rng.randrange(3); b = rng.randrange(3)
        F = list(E); ei = list(F[i]); ej = list(F[j]); ei[a], ej[b] = ej[b], ei[a]
        if len(set(ei)) < 3 or len(set(ej)) < 3: continue
        F[i], F[j] = tuple(sorted(ei)), tuple(sorted(ej))
        if not ok(n, F): continue
        new = worst(n, F)
        d = (cur[0] - new[0]) * 3 + (cur[2] - new[2]) + 0.01 * (new[1] - cur[1])
        if d >= 0 or rng.random() < 2.718 ** (d / T):
            E, cur = F, new
            if (cur[0], cur[2]) < (best[0], best[2]):
                best = cur; print("step", step, "worst-local-margin", cur[0], "count", cur[1], "opt-margin", cur[2], flush=True)
            if cur[0] < 0: print("COUNTEREXAMPLE", sorted(E), flush=True)
        T = max(0.05, T * 0.999)
        if step % 500 == 0: print("progress step", step, "current", cur, flush=True)
    print("END best", best, flush=True)


if __name__ == "__main__":
    main()
