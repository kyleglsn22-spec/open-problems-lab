# Independent check of a k x k x 3 stack: no monochromatic 2x2x2 box between any two slices; count constant cells.
import sys, itertools
rows=[l.strip() for l in open(sys.argv[1]) if l.strip() and not l.startswith('#')]
k=len(rows[0]); A=[[list(map(int,r)) for r in rows[t*k:(t+1)*k]] for t in range(3)]
bad=0
for t,u in itertools.combinations(range(3),2):
  for g in (0,1):
    for x1,x2 in itertools.combinations(range(k),2):
      common=sum(1 for y in range(k) if A[t][x1][y]==A[u][x1][y]==A[t][x2][y]==A[u][x2][y]==g)
      bad+= common*(common-1)//2
N=sum(1 for x in range(k) for y in range(k) if A[0][x][y]==A[1][x][y]==A[2][x][y])
print('k',k,'monochromatic boxes',bad,'constant cells',N)
