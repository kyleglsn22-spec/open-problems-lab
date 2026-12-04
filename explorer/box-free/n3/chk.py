import sys
L=[l.strip() for l in open(sys.argv[1]) if set(l.strip())<=set('01') and l.strip()]
k=len(L[0]); A=[[list(map(int,L[z*k+r])) for r in range(k)] for z in range(3)]
boxes=0; sizes=[]
for (s,t) in [(0,1),(0,2),(1,2)]:
    for g in (1,0):
        M=[sum(1<<j for j in range(k) if A[s][i][j]==g and A[t][i][j]==g) for i in range(k)]
        sizes.append(sum(bin(m).count('1') for m in M))
        for i in range(k):
            for j in range(i+1,k):
                x=bin(M[i]&M[j]).count('1'); boxes+=x*(x-1)//2
con=[[int(A[0][r][c]==A[1][r][c]==A[2][r][c]) for c in range(k)] for r in range(k)]
print('boxes',boxes,'slots',sizes,'N',sum(map(sum,con)))
print('row consts',[sum(r) for r in con]); print('col consts',[sum(con[r][c] for r in range(k)) for c in range(k)])
