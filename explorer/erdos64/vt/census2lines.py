"""Stream Potocnik-Spiga-Verret cubic vertex-transitive census (Census3valentVTgraphs.txt) to vtcyc input lines."""
import sys, re
name = None
for line in sys.stdin:
    line = line.strip()
    if '|GrphUnd' in line:
        n, k, _ = line.split('|'); name = f"VT{n}.{k}"; N = int(n)
    elif line.startswith('[') and name:
        sets = re.findall(r'\{([^}]*)\}', line)
        rows = [[int(x) - 1 for x in s.split(',')] for s in sets]
        assert len(rows) == N and all(len(r) == 3 for r in rows), name
        print(name, N, ' '.join(str(w) for r in rows for w in r))
        name = None
