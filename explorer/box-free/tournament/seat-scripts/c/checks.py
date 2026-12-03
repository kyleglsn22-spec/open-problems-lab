import itertools, math
# (1) Lemma 2 at threshold S: a row of degree d>=6 forces ones <= bound(d)
def maxones_with_row(d):
    cols=20-d; cap=math.comb(cols,2)
    # 19 rows, maximise ones subject to sum C(r,2) <= cap : greedy by marginal cost r
    r=[0]*19; cost=0; ones=0
    while True:
        i=min(range(19),key=lambda j:r[j])
        if r[i]>=cols or cost+r[i]>cap: break
        cost+=r[i]; r[i]+=1; ones+=1
    return d+19+ones
print("max ones of a C4-free 20x20 with a row of degree d (counting bound):",{d:maxones_with_row(d) for d in range(6,12)})
# (2) inequality sum_{i<j}|b_i+b_j| >= 9*sum|b_i| for 20 integers in [-3,3]
vals=[-3,-2,-1,0,1,2,3]; worst=None
def comps(n,k):
    if k==1: yield (n,); return
    for a in range(n+1):
        for rest in comps(n-a,k-1): yield (a,)+rest
for c in comps(20,7):
    S=sum(c[i]*abs(vals[i]) for i in range(7))
    if S==0: continue
    L=0
    for i in range(7):
        L+=math.comb(c[i],2)*abs(2*vals[i])
        for j in range(i+1,7): L+=c[i]*c[j]*abs(vals[i]+vals[j])
    ratio=L/S
    if worst is None or ratio<worst[0]: worst=(ratio,c)
print("min of sum|b_i+b_j| / sum|b_i| over 20 integers in [-3,3]:",worst)
# (3) row identity on the 16-cube: for each x, sum over pairs of z of (#agree) = sum_y C(r,2)+C(k-r,2)
import os
p=(__import__('os').path.dirname(__import__('os').path.abspath(__file__))+'/../../../cube16.txt')
rows=[l.strip() for l in open(p) if l.strip()]
k=16; c=[[[int(rows[x][k*y+z]) for z in range(k)] for y in range(k)] for x in range(k)]
ok=True
for x in range(k):
    lhs=sum(sum(1 for y in range(k) if c[x][y][i]==c[x][y][j]) for i in range(k) for j in range(i+1,k))
    rhs=sum(math.comb(r,2)+math.comb(k-r,2) for r in (sum(c[x][y]) for y in range(k)))
    ok&=(lhs==rhs)
print("row identity on cube16:",ok)
