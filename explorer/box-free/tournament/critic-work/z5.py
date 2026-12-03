from pgc import *
import itertools
# collineation diag(1,M), M in GL(2,4) of order 5, fixes P=(1,0,0) and line x=0 (dual coords (1,0,0)); P not on that line.
def mat_apply(M,v):
    return norm(tuple(__import__('functools').reduce(lambda a,b:a^b,[MUL[M[i][j]][v[j]] for j in range(3)]) for i in range(3)))
def mm(A,B):
    return [[__import__('functools').reduce(lambda a,b:a^b,[MUL[A[i][k]][B[k][j]] for k in range(2)]) for j in range(2)] for i in range(2)]
I2=[[1,0],[0,1]]
found=None
for a,b,c,d in itertools.product(range(4),repeat=4):
    M=[[a,b],[c,d]]
    if MUL[a][d]^MUL[b][c]==0: continue
    X=M;o=1
    while X!=I2: X=mm(X,M);o+=1
    if o==5: found=M;break
M=found; G=[[1,0,0],[0,M[0][0],M[0][1]],[0,M[1][0],M[1][1]]]
pidx={p:i for i,p in enumerate(pts)}
perm=[pidx[mat_apply(G,p)] for p in pts]
# induced action on lines: line L (as set of points) -> image set
lineset=[frozenset(p for p in range(21) if INC[p][L]) for L in range(21)]
lidx={s:i for i,s in enumerate(lineset)}
lperm=[lidx[frozenset(perm[p] for p in lineset[L])] for L in range(21)]
def orbits(pm):
    seen=set();O=[]
    for i in range(21):
        if i in seen: continue
        o=[i];j=pm[i]
        while j!=i:o.append(j);j=pm[j]
        seen|=set(o);O.append(o)
    return O
PO=orbits(perm);LO=orbits(lperm)
print('point orbit sizes',sorted(map(len,PO)),'line orbit sizes',sorted(map(len,LO)))
P=[o for o in PO if len(o)==1][0][0]; l=[o for o in LO if len(o)==1][0][0]
print('fixed point on fixed line?',INC[P][l])
PO5=[o for o in PO if len(o)==5];LO5=[o for o in LO if len(o)==5]
print('block sizes (ones of one row of orbit a in column orbit b):')
for o in PO5:
    print([sum(INC[o[0]][L] for L in ol) for ol in LO5], ' on removed line:',INC[o[0]][l])
