# Per-slot facts used by BF-10, checked on PG(2,4) built from scratch (GF(4) arithmetic).
# For every 95- and 96-one piece listed in BF-9: all row/column deficiencies e = 5 - degree lie in {0,1,2},
# and at most one row or column has e = 2 (none in the 96-piece and in the anti-flag piece).
import itertools
MUL=[[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]]
def norm(v):
    for c in v:
        if c:
            inv=[0,1,3,2][c]; return tuple(MUL[inv][x] for x in v)
vecs=sorted({norm(v) for v in itertools.product(range(4),repeat=3) if any(v)})
assert len(vecs)==21
pts=vecs; lns=vecs
def inc(p,l): return (MUL[p[0]][l[0]]^MUL[p[1]][l[1]]^MUL[p[2]][l[2]])==0
I={(i,j) for i,p in enumerate(pts) for j,l in enumerate(lns) if inc(p,l)}
assert len(I)==105
def profile(P,L,extra=()):
    rows=[i for i in range(21) if i!=P]; cols=[j for j in range(21) if j!=L]
    ones={(i,j) for (i,j) in I if i!=P and j!=L}-set(extra)
    er=[5-sum((i,j) in ones for j in cols) for i in rows]
    ec=[5-sum((i,j) in ones for i in rows) for j in cols]
    return len(ones), er+ec
res={}
P0=0
for L in range(21):
    flag=(P0,L) in I
    n,e=profile(P0,L)
    key=('96 flag' if flag else '95 anti-flag', n, min(e), max(e), e.count(2))
    res[key]=res.get(key,0)+1
    if flag:
        for (i,j) in I:
            if i!=P0 and j!=L:
                n,e=profile(P0,L,[(i,j)])
                key=('95 flag-minus-incidence',n,min(e),max(e),e.count(2))
                res[key]=res.get(key,0)+1
for k,v in sorted(res.items()): print(k,'cases:',v)
# every key has max e <= 2, min e >= 0 and at most one e=2
assert all(k[2]>=0 and k[3]<=2 and k[4]<=1 for k in res)
print("OK: e in {0,1,2}, at most one special per piece; none in 96 and anti-flag pieces")
