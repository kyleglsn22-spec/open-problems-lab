import sys
R=int(sys.argv[1]); txt=open(sys.argv[2]).read()
if 'SAT' not in txt.split('\n')[0] or 'UNSAT' in txt.split('\n')[0]: print(txt[:100]); sys.exit()
print(txt.split('\n')[0])
v=[int(x) for x in txt.split('\nv')[1].split()]
val={abs(x):x>0 for x in v}
A=[[[int(val[1+s*R*20+r*20+c]) for c in range(20)] for r in range(R)] for s in range(3)]
for s,t in ((0,1),(0,2),(1,2)):
    for g in (1,0):
        S=[[int(A[s][r][c]==g and A[t][r][c]==g) for c in range(20)] for r in range(R)]
        bad=sum(1 for r in range(R) for r2 in range(r+1,R) if sum(x&y for x,y in zip(S[r],S[r2]))>1)
        print(s,t,g,'size',sum(map(sum,S)),'bad',bad,'rowdeg',[sum(x) for x in S])
N=[sum(A[0][r][c]==A[1][r][c]==A[2][r][c] for c in range(20)) for r in range(R)]
print('const per row',N,'total',sum(N))
for s in range(3): print('\n'.join(''.join(map(str,r)) for r in A[s])); print()
