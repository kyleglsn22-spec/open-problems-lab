"""Independent check of a grow log: rebuild the whole graph from the last logged state and confirm with a fresh
SAT call that it has no total colouring from the logged lists. Also reports the list sizes."""
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from hunt import State, full_graph
from blocks import colourable
for f in sys.argv[1:]:
    L = [json.loads(l) for l in open(f) if l.strip()]
    steps = [r for r in L if r['unit'] == 'step']
    last = steps[-1]
    st = State(4, last['P']); st.load(last['state'])
    GV, GE, GL = full_graph(4, st.lists, st.cross_lists)
    ok, _ = colourable(GV, GE, GL)
    from collections import Counter
    print(f, 'steps', len(steps) - 1, 'deficit', st.deficit(), 'list sizes', dict(Counter(len(v) for v in GL.values())),
          'colourable:', ok)
