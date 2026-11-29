"""Independent brute-force check of cube12.txt: 12 lines, each 144 characters ('0'/'1'); line x, character
12*y + z is the colour of (x, y, z). Checks every axis-parallel 2x2x2 box (all 287,496) and prints counts."""
import itertools, sys
rows = [l.strip() for l in open(sys.argv[1] if len(sys.argv) > 1 else 'cube12.txt') if l.strip()]
n = len(rows)
assert n == 12 and all(len(r) == n * n and set(r) <= {'0', '1'} for r in rows)
c = lambda x, y, z: rows[x][n * y + z]
pairs = list(itertools.combinations(range(n), 2))
boxes = mono = 0
for (a, b) in pairs:
    for (d, e) in pairs:
        for (f, g) in pairs:
            boxes += 1
            s = {c(x, y, z) for x in (a, b) for y in (d, e) for z in (f, g)}
            if len(s) == 1: mono += 1
ones = sum(r.count('1') for r in rows)
print(f'n={n} boxes={boxes} monochromatic={mono} ones={ones}')

# Cross-check: the `rows` table in Lab/BoxFree/Cube12.lean encodes the same colouring
# (rows[x][y] has bit z = colour of (x, y, z)).
import os, re
lean = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'Lab', 'BoxFree', 'Cube12.lean')
if os.path.exists(lean):
    src = open(lean).read()
    body = src[src.index('def rows'):]
    body = body[body.index(':= [') + 4:body.index(']]') + 1]
    table = [[int(v) for v in re.findall(r'\d+', r)] for r in re.findall(r'\[([^\]]*)\]', body)]
    same = table == [[sum(int(c(x, y, z)) << z for z in range(n)) for y in range(n)] for x in range(n)]
    print('Lean rows table matches:', same)
