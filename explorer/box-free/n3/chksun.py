import sys
L=[l.strip() for l in open(sys.argv[1]) if l.strip()]
G=[[list(map(int,L[q*20+r])) for r in range(20)] for q in range(3)]
for q in range(3):
    M=[sum(1<<c for c in range(20) if G[q][r][c]) for r in range(20)]
    c4=sum(1 for i in range(20) for j in range(i+1,20) if bin(M[i]&M[j]).count('1')>1)
    print('piece',q,'ones',sum(map(sum,G[q])),'row pairs sharing >1 column',c4)
m=[[sum(G[q][r][c] for q in range(3)) for c in range(20)] for r in range(20)]
print('in all three:',sum(x==3 for r in m for x in r),' in exactly two:',sum(x==2 for r in m for x in r),' union:',sum(x>0 for r in m for x in r))
