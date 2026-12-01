# On-call 38 L2 follow-up (see saturated_ladder.py docstring). usage: python3 ladder/<this file> from aprime/
import sys, collections, itertools; sys.argv=['x']
sys.path.insert(0,'__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)), "..")')
import saturated_ladder as S
from aprime_core import H, has_f7
def why(n,E):
    h=H(n)
    for e in E:
        e=tuple(sorted(e))
        if not h.linear_ok(e): return 'linear'
        if not h.sparse_ok(e): return 'sparse'
        h.add(e)
        if not h.q8_ok(e): return 'q8'
    return 'f7' if has_f7(h) else 'ok'
for K in (1,2):
    n,E=S.reader(K); seen=set(); stack=[(n,E)]; reasons=collections.Counter()
    while stack:
        n,E=stack.pop(); key=(n,tuple(sorted(E)))
        if key in seen: continue
        seen.add(key); st=S.steps(n,E)
        if not st:
            deg=collections.Counter(v for e in E for v in e)
            for v in range(n):
                if deg[v]!=2: continue
                ev=[e for e in E if v in e]; nb=sorted(set(ev[0]+ev[1])-{v}); rest=[e for e in E if v not in e]
                for g in itertools.combinations(nb,3):
                    n2,E2=S.relabel(n,rest+[g],{v})
                    # put new edge last so the reason refers to it
                    gi=[e for e in E2 if e not in [tuple(sorted(x)) for x in S.relabel(n,rest,{v})[1]]]
                    order=[e for e in E2 if e not in gi]+gi
                    reasons[why(n2,order)]+=1
        for k,n2,E2 in st: stack.append((n2,E2))
    print('S_%d stuck rungs: reasons H2 fails'%K, dict(reasons))
