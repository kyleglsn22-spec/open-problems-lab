"""Check Larson's Example 1.4 (arXiv 2607.02208): rank-9 binary matroid on 18 elements.
Lists s(B) over complementary basis pairs {B, B^c}."""
from itertools import combinations
from collections import Counter
ROWS = """
001100010101000000
010101000000110000
000000110000010101
111100000000000000
001111000000000000
000000111100000000
000000110011000000
000000000000111100
000000000000110011""".split()
assert len(ROWS) == 9 and all(len(r) == 18 for r in ROWS)
col = [sum(int(ROWS[i][j]) << i for i in range(9)) for j in range(18)]
def rank(vs):
    basis = {}
    r = 0
    for v in vs:
        while v:
            h = v.bit_length() - 1
            if h in basis: v ^= basis[h]
            else: basis[h] = v; r += 1; break
    return r
assert rank(col) == 9
def s(B): return sum(1 for i in range(9) if (2*i in B) != (2*i+1 in B))
cnt = Counter(); need = 0
for B in combinations(range(18), 9):
    Bs = set(B); C = [j for j in range(18) if j not in Bs]
    sb = s(Bs)
    if sb in (1, 5): need += 1
    if rank([col[j] for j in B]) == 9 and rank([col[j] for j in C]) == 9:
        cnt[sb] += 1
print("s values over B with B, B^c both bases:", dict(sorted(cnt.items())))
print("9-sets with s in {1,5}:", need)
for B in ([1,2,3,7,8,9,13,14,15],[1,2,3,5,7,9,11,13,15],[1,3,5,7,9,11,13,15,18]):
    B0 = [b-1 for b in B]; C = [j for j in range(18) if j not in B0]
    print(B, s(set(B0)), rank([col[j] for j in B0]), rank([col[j] for j in C]))
