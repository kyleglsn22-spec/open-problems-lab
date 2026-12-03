"""Independent checker for a 0/1 matrix printed by z95.py (stdin): C4-free, count, maximal, degrees."""
import sys, itertools
M=[[int(c) for c in l.strip()] for l in sys.stdin if set(l.strip())<= {'0','1'} and l.strip()]
N=len(M)
c4=any(sum(M[i][j]*M[k][j] for j in range(N))>=2 for i,k in itertools.combinations(range(N),2))
def closes(i,j):
    return any(M[i2][j] and M[i][j2] and M[i2][j2] for i2 in range(N) for j2 in range(N) if i2!=i and j2!=j)
maximal=all(M[i][j] or closes(i,j) for i in range(N) for j in range(N))
print('N',N,'ones',sum(map(sum,M)),'C4',c4,'maximal',maximal,'rowdeg',sorted(map(sum,M)),'coldeg',sorted(sum(M[i][j] for i in range(N)) for j in range(N)))
