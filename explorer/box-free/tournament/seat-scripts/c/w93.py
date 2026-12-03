# A C4-free 20x20 matrix with 93 ones and a row of degree 6: not embeddable in PG(2,4).
# rows = lines of PG(2,4) other than l ; columns = points other than a,b (a,b on l) plus one new column
# carrying a single one, placed on a line of degree 5.
import sys, itertools
sys.path.insert(0,(__import__('os').path.dirname(__import__('os').path.abspath(__file__))+'/../../../stability'))
from pg import plane
pts,idx,lines,_=plane(4)
l=0; a,b=sorted(lines[l])[:2]
R=[j for j in range(21) if j!=l]; C=[p for p in range(21) if p not in (a,b)]
M=[[1 if p in lines[j] else 0 for p in C]+[0] for j in R]
x=next(i for i in range(20) if sum(M[i])==5); M[x][19]=1
ones=sum(map(sum,M))
c4=any(sum(M[r][c]&M[s][c] for c in range(20))>1 for r,s in itertools.combinations(range(20),2))
print("ones",ones,"max row degree",max(map(sum,M)),"has C4:",c4, "col degrees",sorted(sum(M[r][c] for r in range(20)) for c in range(20)))
