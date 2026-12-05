# BF-11 sharpness: a C4-free 20 x 20 matrix with 93 ones and a row of degree 6, so it does not embed in PG(2,4)
# (every row of PG(2,4) minus a point and a line has at most 5 ones). Own PG(2,4) from GF(4) arithmetic.
import itertools
MUL=[[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]]
def norm(v):
    for c in v:
        if c: inv=[0,1,3,2][c]; return tuple(MUL[inv][x] for x in v)
P=sorted({norm(v) for v in itertools.product(range(4),repeat=3) if any(v)})
inc=lambda p,l: (MUL[p[0]][l[0]]^MUL[p[1]][l[1]]^MUL[p[2]][l[2]])==0
l0=P[0]; on=[p for p in P if inc(p,l0)]; a,b=on[0],on[1]
rows=[l for l in P if l!=l0]                      # 20 lines other than l0
cols=[p for p in P if p not in (a,b)]             # 19 points other than a, b
M=[[1 if inc(p,l) else 0 for p in cols]+[0] for l in rows]
x=next(i for i in range(20) if sum(M[i])==5); M[x][19]=1   # new column with one 1 on a degree-5 row
ones=sum(map(sum,M))
c4=any(sum(M[r][c]&M[s][c] for c in range(20))>1 for r,s in itertools.combinations(range(20),2))
print("ones",ones,"max row degree",max(map(sum,M)),"C4-free",not c4)
assert ones==93 and max(map(sum,M))==6 and not c4
