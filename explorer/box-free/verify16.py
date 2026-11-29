#!/usr/bin/env python3
"""Independent checks for the box-free 16-cube (BF-5).
  python3 -I verify16.py cube16.txt
1. brute force over all C(16,2)^3 boxes (no numpy, no SAT code);
2. the Lean table Lab/BoxFree/Cube16.lean `rows` is the same colouring (bit z of rows[x][y] = character 16y+z of line x);
3. the colouring is the doubling of doubling/f8.json; the 15-cube (drop value 15 on every axis) is box-free too."""
import sys, os, re, json, itertools
here = os.path.dirname(os.path.abspath(__file__))
L = [l.strip() for l in open(sys.argv[1]) if l.strip()]
n = len(L); assert n == 16 and all(len(l) == n * n for l in L)
c = [[[int(L[x][n * y + z]) for z in range(n)] for y in range(n)] for x in range(n)]
def mono(c, n):
    bad = 0
    for x1, x2 in itertools.combinations(range(n), 2):
        for y1, y2 in itertools.combinations(range(n), 2):
            for z1, z2 in itertools.combinations(range(n), 2):
                s = sum(c[x][y][z] for x in (x1, x2) for y in (y1, y2) for z in (z1, z2))
                bad += s in (0, 8)
    return bad
print("n=16 boxes=%d monochromatic=%d ones=%d" % (len(list(itertools.combinations(range(n), 2))) ** 3, mono(c, 16), sum(map(sum, map(lambda p: map(sum, p), c)))))
src = open(os.path.join(here, "..", "..", "Lab", "BoxFree", "Cube16.lean")).read()
body = src[src.index("def rows"):]; body = body[body.index("[") + 1: body.index("]]") + 1]
rows = [list(map(int, re.findall(r"\d+", r))) for r in re.findall(r"\[([^\]]*)\]", body)]
assert len(rows) == 16 and all(len(r) == 16 for r in rows)
print("lean rows match:", all(((rows[x][y] >> z) & 1) == c[x][y][z] for x in range(n) for y in range(n) for z in range(n)))
f = json.load(open(os.path.join(here, "doubling", "f8.json")))["f"]; k = 8
F = lambda x, y, z: int(f[x][y * k + z])
print("is doubling of f8:", all(c[x][y][z] == F(x % k, y % k, z % k) ^ (x >= k) ^ (y >= k) ^ (z >= k) for x in range(n) for y in range(n) for z in range(n)))
print("n=15 restriction monochromatic=%d" % mono(c, 15))
