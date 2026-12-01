# On-call 38 L2 follow-up (see saturated_ladder.py docstring). usage: python3 ladder/<this file> from aprime/
import sys; sys.argv=['x']
sys.path.insert(0,'__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)), "..")')
import saturated_ladder as S
for K in range(3):
    n,E=S.reader(K); r,b,c=S.dfs_path(n,E)
    print('S_%d'%K,'nodes',c,'path to single edge:' if r else 'NO path within budget; deepest stuck path:', r or b, flush=True)
