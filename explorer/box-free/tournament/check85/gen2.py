"""Sanity check for mkplanes.derive: re-derive the 10 derived planes of the standard plane, and list the
second generation (derived planes of the derived planes) by how many lines they share with the standard."""
import sys, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from collections import Counter
from mkplanes import PLANES, STD, canon, derive
base = [canon(P) for P in PLANES]; bset = {frozenset(p) for p in base}
d1 = [frozenset(Q) for D in itertools.combinations(range(5), 3) for Q in derive(base[0], D)]
print('derived planes of the standard plane:', len(d1), '| all in the base list:', all(q in bset for q in d1),
      '| distinct:', len(set(d1)))
gen2 = set()
for P in base[1:]:
    for D in itertools.combinations(range(5), 3):
        for Q in derive(P, D): gen2.add(frozenset(Q))
print('second generation:', len(gen2), 'planes; shared lines with standard ->', dict(sorted(Counter(len(q & frozenset(STD)) for q in gen2).items())))
