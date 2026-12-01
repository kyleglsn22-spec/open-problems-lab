# On-call 38 L2 follow-up (see saturated_ladder.py docstring). usage: python3 ladder/<this file> from aprime/
import sys, collections; sys.argv=['x']
sys.path.insert(0,'__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)), "..")')
import saturated_ladder as S
from aprime_core import alpha
def canon(n,E):
    # cheap invariant: sorted degree sequence + slack + edge count (not a full canonical form)
    d=collections.Counter(v for e in E for v in e)
    return (n,S.slack(n,E),tuple(sorted(d.values())))
for K in range(3):
    n,E=S.reader(K); seen=set(); term=collections.Counter(); stack=[(n,E)]
    while stack:
        n,E=stack.pop(); key=(n,tuple(sorted(E)))
        if key in seen: continue
        seen.add(key); st=S.steps(n,E)
        if not st: term[canon(n,E)]+=1
        for k,n2,E2 in st: stack.append((n2,E2))
    print('S_%d'%K,'labelled nodes',len(seen),'terminal (n, slack, degrees): count',dict(term),flush=True)
