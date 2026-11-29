from itertools import combinations
exec(open('check.py').read().split('def s(B)')[0])
def s(m): return sum(1 for i in range(9) if ((m>>(2*i))&1) != ((m>>(2*i+1))&1))
FULL=(1<<18)-1
targets=[m for m in range(1<<18) if bin(m).count('1')==9 and s(m) in (1,5)]
zs=[]
for k in range(1,9):
    for c in combinations(range(18),k):
        x=0
        for j in c: x^=col[j]
        if x==0:
            m=sum(1<<j for j in c)
            if not any((z&m)==z for z in zs): zs.append(m)
print("circuits up to size 8:",len(zs), Counter(bin(z).count('1') for z in zs))
# greedy cover
left=set(targets); chosen=[]
while left:
    best=max(zs,key=lambda z: sum(1 for m in left if (m&z)==z or ((FULL^m)&z)==z))
    cov={m for m in left if (m&best)==best or ((FULL^m)&best)==best}
    if not cov: print("UNCOVERED",len(left)); break
    chosen.append(best); left-=cov
print("chosen",len(chosen),[bin(z).count('1') for z in chosen])
print([[j for j in range(18) if z>>j&1] for z in chosen])
