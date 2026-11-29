"""Independent check of the box-free 14-cube in certs/cube14_chunk8.json (pure Python, no Lean)."""
import json, itertools, pathlib, sys
d = json.load(open(pathlib.Path(__file__).parent / "certs" / "cube14_chunk8.json"))
C, n = d["colouring"], d["n"]
assert n == 14 and len(C) == n and all(len(s) == n * n for s in C)
col = lambda x, y, z: C[x][y * n + z]
bad = 0
for x1, x2 in itertools.combinations(range(n), 2):
    for y1, y2 in itertools.combinations(range(n), 2):
        for z1, z2 in itertools.combinations(range(n), 2):
            if len({col(x, y, z) for x in (x1, x2) for y in (y1, y2) for z in (z1, z2)}) == 1:
                bad += 1
print("monochromatic boxes:", bad)
sys.exit(1 if bad else 0)
