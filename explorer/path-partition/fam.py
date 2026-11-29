from pp import check, L
base=[4,17,4,1,1,4,1,22,10]; ic=[1,1,2,3,4,2,2,3,4]
print('base',check(base,ic))
for X in range(9):
    ok=[]
    for k in (1,2,3,5,10,30):
        s=list(base); s[X]+=k; ok.append(check(s,ic) is None)
    print(L[X],ok)
# try adding w to triples
import itertools
for T in itertools.combinations(range(9),3):
    if all(check([base[i]+(w if i in T else 0) for i in range(9)],ic) is None for w in (1,2,3,7,20,50)):
        print('triple',[L[i] for i in T])
for T in itertools.combinations(range(9),2):
    if all(check([base[i]+(w if i in T else 0) for i in range(9)],ic) is None for w in (1,2,3,7,20,50)):
        print('pair',[L[i] for i in T])
