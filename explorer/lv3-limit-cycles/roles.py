"""Restoration 'role table' (ledger/lv3-cycle-forever.md).

Two species remain, linked by some interaction (or none). A third species joins: it may have any interaction with
each of them. For every choice we report what the resulting 3-species Lotka-Volterra web (all self-limited) can do:
  NEVER     no periodic orbit for any strengths (LV3-B2)
  RUNAWAY   can cycle, but only with runaway mutualism, so never with all species bounded (LV3-V2;
            for tri12 entries only Hopf-born cycles are covered)
  FOREVER   can cycle forever with every species persisting: certified supercritical Hopf + permanence (LV3-V1)

    python3 roles.py
"""
import itertools
from classify import TYPES, matrix, canon, balanced, p_forest
from patterns import PATTERNS

FOREVER = {canon(PATTERNS[n]['A']) for n in
           ['path_C_eats', 'path_C_eaten'] + [f'tri{k:02d}' for k in (0, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15)]
           if n != 'tri12'}
RUNAWAY = {canon(PATTERNS[n]['A']) for n in ['path_M_eats', 'path_M_eaten', 'tri12']}
PAIR = {'0': 'no link', 'C': 'competitors', 'M': 'mutualists', 'P>': 'A eats B'}
# newcomer N's relation to A (edge (A,N)) or to B (edge (B,N)); P> on (X,N) means X eats N
REL = {'0': 'none', 'C': 'competes', 'M': 'mutualist', 'P>': 'is eaten by', 'P<': 'eats'}


def verdict(A):
    if balanced(A) or p_forest(A):
        return 'NEVER'
    c = canon(A)
    return 'FOREVER' if c in FOREVER else 'RUNAWAY' if c in RUNAWAY else '??'


if __name__ == '__main__':
    assert len(FOREVER) == 15 and len(RUNAWAY) == 3
    for pt, pname in PAIR.items():                  # species A = 1, B = 2, newcomer N = 3
        print(f'\n== Remaining pair: {pname}')
        rows = {}
        for ta, tb in itertools.product(TYPES, repeat=2):
            rows.setdefault(verdict(matrix((pt, ta, tb))), []).append((ta, tb))
        for v in ('FOREVER', 'RUNAWAY', 'NEVER', '??'):
            items = rows.get(v, [])
            if v == '??' and not items:
                continue
            print(f'  {v:8s} {len(items):2d}: ' + ', '.join(f'(N {REL[a]} A; N {REL[b]} B)' for a, b in items))
