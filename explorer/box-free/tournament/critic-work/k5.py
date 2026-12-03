from pgc import *
# Y11 kappa test: PG(2,4) minus line l and points a,b,c,d on l (rows=lines != l, cols = 17 points) + three pendant columns on one degree-5 row
P=0; l=next(c for c in range(21) if INC[P][c])
onl=[p for p in range(21) if INC[p][l]]
for k in (2,3,4,5):
    rem=onl[:k]
    rows=[L for L in range(21) if L!=l]; cols=[p for p in range(21) if p not in rem]
    M=[[INC[p][L] for p in cols]+[0]*(k-1) for L in rows]
    r=max(range(20),key=lambda i:sum(M[i]))
    for t in range(k-1): M[r][len(cols)+t]=1
    assert all(len(x)==20 for x in M)
    ones=sum(map(sum,M)); T=[list(c) for c in zip(*M)]
    X=sum((5-sum(x))*(4-sum(x)) for x in M)+sum((5-sum(x))*(4-sum(x)) for x in T)
    print('k',k,'ones',ones,'deficit',96-ones,'C4free',c4free(M),'X',X,'5*deficit',5*(96-ones),'max row',max(map(sum,M)))
Z=[[0]*20 for _ in range(20)]
print('zero matrix X',800,'5*96',480)
