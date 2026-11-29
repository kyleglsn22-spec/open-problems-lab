from pp import check, SEL4
from lpcheck import lp_feasible
ic=[1,1,2,3,4,2,2,3,4]; bad=[]
for w in range(0,201):
    for e in (0,1):
        s=[4,17+w+e,4,1,1,4,1,22+w,10]
        if any(lp_feasible(s,ic,S) for S in SEL4): bad.append((w,e))
print('LP-feasible cases:',bad[:10],len(bad))
