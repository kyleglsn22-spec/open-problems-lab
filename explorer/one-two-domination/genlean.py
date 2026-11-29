#!/usr/bin/env python3
"""Generate a single-file draft of claim OT-1 from h1.py's graph H(1) (untrusted helper).

The committed Lean files were made from this output by hand: definitions moved to Basic.lean,
the two searches to Search12*.lean / SearchInd.lean, and the gamma_{1,2} search split into cases
on b0..b4 (vertices a1, a2, u01, u02, u03) so each kernel check stays under about 8 GB.
Connectivity of H(1) (a BFS tree) was added by hand to Basic.lean.
"""
import itertools, sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from h1 import N, n, E, names, is12, ind2

R0 = sorted(next(set(c) for c in itertools.combinations(range(n), 12) if ind2(set(c))))
S0 = sorted(next(set(c) for c in itertools.combinations(range(n), 13) if is12(set(c))))
nb = [sorted(N[v]) for v in range(n)]
ready = {k: [v for v in range(n) if max([v] + nb[v]) == k] for k in range(n)}
bs = lambda v: f"b{v}"
vec = "![" + ", ".join(bs(i) for i in range(n)) + "]"

def nested(cond, final):
    out = []
    for k in range(n):
        out.append(f"    ∀ {bs(k)} : Bool,")
        for v in ready[k]:
            x, y, z = nb[v]
            out.append(f"    {cond} {bs(v)} {bs(x)} {bs(y)} {bs(z)} →")
    out.append(f"    {final} →\n    False")
    return "\n".join(out)

def args(lem, setname, hyp):
    out = []
    for k in range(n):
        out.append(f"(decide ({k} ∈ {setname}))")
        for v in ready[k]:
            x, y, z = nb[v]
            out.append(f"({lem} {hyp} {v} {x} {y} {z} (nbr_{v}) (by decide) (by decide) (by decide))")
    return "\n      ".join(out)

fs = lambda xs: "{" + ", ".join(str(x) for x in xs) + "}"
nbr_lemmas = "\n\n".join(
    f"theorem nbr_{v} : H.neighborFinset {v} = {fs(nb[v])} := by\n  ext u\n  simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]\n  revert u\n  decide +kernel"
    for v in range(n))

order = ", ".join(f"{names[i]} = {i}" for i in range(n))
print(open(__file__.rsplit('/', 1)[0] + "/template.lean").read()
      .replace("@EDGES@", ", ".join(f"({a}, {b})" for a, b in E))
      .replace("@ORDER@", order)
      .replace("@NBR@", nbr_lemmas)
      .replace("@SEARCH12@", nested("DomCond", f"∑ i : Fin 20, ({vec} i).toNat ≤ 12"))
      .replace("@SEARCHIND@", nested("IndCond", f"13 ≤ ∑ i : Fin 20, ({vec} i).toNat"))
      .replace("@ARGS12@", args("domCond_of", "S", "h"))
      .replace("@ARGSIND@", args("indCond_of", "R", "h"))
      .replace("@R0@", fs(R0)).replace("@S0@", fs(S0)))
