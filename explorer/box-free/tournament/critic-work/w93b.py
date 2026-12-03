from pgc import *
P=0; l=next(c for c in range(21) if INC[P][c])
onl=[p for p in range(21) if INC[p][l]]; a,b,c=onl[0],onl[1],onl[2]
rows=[L for L in range(21) if L!=l]; cols=[p for p in range(21) if p not in (a,b)]
M=[[INC[p][L] for p in cols]+[0] for L in rows]
x=next(i for i in range(20) if M[i][cols.index(c)])       # a line through c (degree 5)
p1=next(j for j in range(19) if M[x][j] and j!=cols.index(c))  # a full point on x
others=[i for i in range(20) if M[i][p1] and i!=x]; assert len(others)==4
for i in others[2:]: M[i][p1]=0; M[i][19]=1
M[x][19]=1
T=[list(r) for r in zip(*M)]
print('ones',sum(map(sum,M)),'C4free',c4free(M),'row degs',sorted(map(sum,M)),'col degs',sorted(map(sum,T)))
print('\n'.join(''.join(map(str,r)) for r in M))
