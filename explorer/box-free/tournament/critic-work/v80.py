import sys
B=[b.split() for b in open(__import__('os').path.dirname(__import__('os').path.abspath(__file__))+'/../seat-scripts/a/stack80.txt').read().strip().split('\n\n')]
assert len(B)==3 and all(len(b)==20 and all(len(r)==20 for r in b) for b in B)
A=[[[int(ch) for ch in r] for r in b] for b in B]
N=sum(A[0][i][j]==A[1][i][j]==A[2][i][j] for i in range(20) for j in range(20))
print('N',N, 'N1',sum(A[0][i][j]==A[1][i][j]==A[2][i][j]==1 for i in range(20) for j in range(20)))
tot=0
for s in range(3):
  for t in range(s+1,3):
    for g in (0,1):
      S=[[A[s][i][j]==g and A[t][i][j]==g for j in range(20)] for i in range(20)]
      bad=0
      for i in range(20):
        for k in range(i+1,20):
          c=sum(S[i][j] and S[k][j] for j in range(20))
          if c>=2: bad+=1
      sz=sum(map(sum,S)); tot+=sz
      print(s,t,g,'size',sz,'badpairs',bad,'rowdeg',sorted(map(sum,S)),'coldeg',sorted(map(sum,zip(*S))))
print('S3',tot, 400+2*N)
# direct box check
import itertools
cnt=0
for i in range(20):
  for k in range(i+1,20):
    for j in range(20):
      for l in range(j+1,20):
        v=[A[z][a][b] for z in range(3) for a in (i,k) for b in (j,l)]
        for z1,z2 in ((0,1),(0,2),(1,2)):
          w=[A[z][a][b] for z in (z1,z2) for a in (i,k) for b in (j,l)]
          if len(set(w))==1: cnt+=1
print('mono boxes',cnt)
print('slice weights',[sum(map(sum,a)) for a in A])
