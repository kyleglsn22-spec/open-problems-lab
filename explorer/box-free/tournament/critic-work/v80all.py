import sys, itertools
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__))+'/../seat-scripts/a')
from affine80 import build
def mycheck(A):
    out=[]
    for s in range(3):
        for t in range(s+1,3):
            for g in (1,0):
                S=[sum(1<<j for j in range(20) if A[s][i][j]==g and A[t][i][j]==g) for i in range(20)]
                bad=sum(1 for i in range(20) for k in range(i+1,20) if bin(S[i]&S[k]).count('1')>1)
                out.append((sum(bin(x).count('1') for x in S),bad))
    N=sum(A[0][i][j]==A[1][i][j]==A[2][i][j] for i in range(20) for j in range(20))
    return out,N
res=set()
for types in itertools.product((0,1),repeat=5):
    o,N=mycheck(build(types)); res.add((tuple(sorted(x[0] for x in o)),max(x[1] for x in o),N))
print(res)
