# Translation-invariant ("common affine block") 20x20x3 stack: N = 80 constant cells, box-free.
import itertools, sys
MUL=[[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]]
def build(types=(0,0,1,1,1), rows=None):
    # types[k]: 0 = star (core colour 1), 1 = triangle (core colour 0) for class k (slopes 0..3, vertical = 4)
    star=[{0,1},{0,2},{0,3}]; tri=[{0,1},{0,2},{1,2}]
    V=[[ (star if types[k]==0 else tri)[i] for k in range(5)] for i in range(3)]
    A=[[[0]*20 for _ in range(20)] for _ in range(3)]
    for x in range(4):
        for y in range(4):
            r=4*x+y
            for m in range(4):
                for c in range(4):
                    v=y^MUL[m][x]^c
                    for i in range(3): A[i][r][4*m+c]=int(v in V[i][m])
            for c in range(4):
                v=x^c
                for i in range(3): A[i][r][16+c]=int(v in V[i][4])
    pats=[(1,1,0),(1,0,1),(0,1,1),(0,0,1),(0,1,0),(1,0,0)]
    rows=rows or [[0,1,2,3,4],[1,2,3,4,5],[2,3,4,5,0],[3,4,5,0,1]]
    for a in range(4):
        for k in range(5):
            for c in range(4):
                for i in range(3): A[i][16+a][4*k+c]=pats[rows[a][k]][i]
    return A
def check(A):
    n=len(A[0]); boxes=0; sizes=[]
    for (s,t) in [(0,1),(0,2),(1,2)]:
        for g in (1,0):
            M=[sum(1<<j for j in range(n) if A[s][i][j]==g and A[t][i][j]==g) for i in range(n)]
            sizes.append(sum(bin(m).count('1') for m in M))
            for i in range(n):
                for j in range(i+1,n):
                    k=bin(M[i]&M[j]).count('1'); boxes+=k*(k-1)//2
    N=sum(1 for i in range(n) for j in range(n) if A[0][i][j]==A[1][i][j]==A[2][i][j])
    return boxes,sizes,N
if __name__=='__main__':
    for types in itertools.product((0,1),repeat=5):
        A=build(types); b,s,N=check(A)
        print(types,'boxes',b,'slots',s,'sum',sum(s),'N',N)
    A=build((0,0,1,1,1))
    open('stack80.txt','w').write('\n\n'.join('\n'.join(''.join(map(str,r)) for r in A[i]) for i in range(3))+'\n')
