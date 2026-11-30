"""Serialize / parse flint fmpq_mpoly polynomials (exact)."""
import re
import flint

def dump(f):
    return {tuple(int(e) for e in k): (int(v.p), int(v.q)) for k, v in f.to_dict().items()}

def load(d, ctx):
    return ctx.from_dict({k: flint.fmpq(a, b) for k, (a, b) in d.items()})

_term = re.compile(r"\s*([+-])?\s*([^+-]+)")

def parse(s, ctx):
    """Parse the str() form of an fmpq_mpoly (terms like -3/4*b^2*p)."""
    names = list(ctx.names())
    n = len(names)
    out = {}
    s = s.strip()
    lead = 1
    if s.startswith("-"):
        lead = -1
        s = s[1:].lstrip()
    toks = re.split(r"\s+([+-])\s+", s)
    sign = 1
    items = [toks[0]] + [toks[i] + toks[i + 1] for i in range(1, len(toks), 2)]
    for idx, it in enumerate(items):
        sg = lead if idx == 0 else 1
        if it[0] in "+-":
            sg = -sg if it[0] == "-" else sg
            it = it[1:]
        coef = flint.fmpq(1)
        exps = [0] * n
        for fac in it.split("*"):
            if not fac:
                continue
            if re.fullmatch(r"\d+(/\d+)?", fac):
                a, _, b = fac.partition("/")
                coef *= flint.fmpq(int(a), int(b) if b else 1)
            else:
                v, _, e = fac.partition("^")
                exps[names.index(v)] += int(e) if e else 1
        k = tuple(exps)
        out[k] = out.get(k, flint.fmpq(0)) + sg * coef
    return ctx.from_dict({k: v for k, v in out.items() if v != 0})
