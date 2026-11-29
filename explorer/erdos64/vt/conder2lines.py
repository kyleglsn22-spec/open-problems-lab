"""Convert Conder's symmcubicgraphs/*.graph.txt (1-based adjacency lists) to vtcyc input lines."""
import sys, re, os
for path in sys.argv[1:]:
    name = os.path.basename(path).replace('.graph.txt', '')
    rows = {}
    for line in open(path):
        m = re.match(r'\s*(\d+)\s+([\d\s]+);', line)
        if m:
            rows[int(m.group(1))] = [int(x) for x in m.group(2).split()]
    n = len(rows)
    assert all(len(rows[v]) == 3 for v in rows), name
    print(name, n, ' '.join(str(w - 1) for v in range(1, n + 1) for w in rows[v]))
