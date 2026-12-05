"""Role table with window widths: combine roles.py (which newcomer roles CAN restore lasting cycles) with
window.py logs (what fraction of random strengths actually do).  NUMERICAL.

    python3 window_table.py [--seed 1]
"""
import json, glob, itertools, sys
from classify import TYPES, matrix, canon
from patterns import PATTERNS
from roles import verdict, PAIR, REL

seed = sys.argv[sys.argv.index('--seed') + 1] if '--seed' in sys.argv else '1'
name_of = {}
for nme, v in PATTERNS.items():
    if nme.startswith('tri') or nme.startswith('path_'):
        name_of.setdefault(canon(v['A']), nme)
win = {}
for f in glob.glob(f'logs/window/*_s{seed}.json'):
    d = json.load(open(f))
    win[d['pattern']] = d
print('| Remaining pair | Newcomer N | Web | Can cycle forever? | Window (cycle) | Robust window (min density >= 5%) |')
print('| --- | --- | --- | --- | --- | --- |')
for pt, pname in PAIR.items():
    rows = []
    for ta, tb in itertools.product(TYPES, repeat=2):
        A = matrix((pt, ta, tb))
        v = verdict(A)
        if v == 'NEVER':
            continue
        nme = name_of[canon(A)]
        d = win.get(nme)
        cf = d['cycle_fraction'] if d else None
        rob = d['robust_cycle_fraction'] if d else None
        rows.append((-(cf or 0), pname, f'N {REL[ta]} A; N {REL[tb]} B', nme, v, cf, rob))
    for _, pname, role, nme, v, cf, rob in sorted(rows):
        f = lambda x: '—' if x is None else f'{100 * x:.2f}%'
        print(f'| {pname} | {role} | `{nme}` | {v} | {f(cf)} | {f(rob)} |')
