"""Read anneal64 output (FOUND line + n adjacency rows) from stdin, write graph6 to stdout."""
import sys
lines = sys.stdin.read().split('\n')
i = next(k for k, l in enumerate(lines) if l.startswith('FOUND'))
n = int(lines[i].split()[1].split('=')[1])
rows = [list(map(int, lines[i + 1 + v].split())) for v in range(n)]
for v in range(n):
    assert len(set(rows[v])) == 3 and v not in rows[v]
    for w in rows[v]: assert v in rows[w]
bits = [1 if j in rows[i2] else 0 for j in range(1, n) for i2 in range(j)]
bits += [0] * (-len(bits) % 6)
hdr = chr(n + 63) if n < 63 else '~' + ''.join(chr(63 + ((n >> s) & 63)) for s in (12, 6, 0))
out = hdr + ''.join(chr(63 + int(''.join(map(str, bits[k:k + 6])), 2)) for k in range(0, len(bits), 6))
print(out)
