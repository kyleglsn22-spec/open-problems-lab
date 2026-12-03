# Y12's own one-hour test at q=3: rows full in all six slots, E12 pinned to the anti-flag piece of PG(2,3).
import itertools, numpy as np, random
pts=[]
for v in itertools.product(range(3),repeat=3):
    if any(v):
        f=next(a for a in v if a); w=tuple((a*f)%3 for a in v)   # f*f=1 mod 3 for f in {1,2}
        if w not in pts: pts.append(w)
assert len(pts)==13
INC=[[int(sum(a*b for a,b in zip(p,l))%3==0) for l in pts] for p in pts]
P=0; l=next(c for c in range(13) if not INC[P][c])
rows=[r for r in range(13) if r!=P]; cols=[c for c in range(13) if c!=l]
M=[[INC[r][c] for c in cols] for r in rows]
assert sum(map(sum,M))==44
full=[i for i in range(12) if sum(M[i])==4]
print('full rows of pinned piece:',len(full))
def configs(row):
    E=[c for c in range(12) if M[row][c]]; O=[c for c in range(12) if not M[row][c]]
    out=[]
    for t in (2,3,4):
        for T in itertools.combinations(E,t):
            m111=sum(1<<c for c in T); m110=sum(1<<c for c in E if c not in T)
            # others: (4-t) of 101, (4-t) of 011, (6-t) of 000, (t-2) each of 001,010,100
            def rec(avail,sizes):
                if not sizes: yield (); return
                for S in itertools.combinations(avail,sizes[0]):
                    rest=[x for x in avail if x not in S]
                    for tail in rec(rest,sizes[1:]): yield (sum(1<<c for c in S),)+tail
            for (m101,m011,m000,m001,m010,m100) in rec(O,[4-t,4-t,6-t,t-2,t-2,t-2]):
                # slots: E12=111|110, E13=111|101, E23=111|011, F12=000|001, F13=000|010, F23=000|100
                out.append((m111|m101, m111|m011, m000|m001, m000|m010, m000|m100, t))
    return np.array(out,dtype=np.int64)
pc=np.array([bin(i).count('1') for i in range(4096)],dtype=np.int8)
r1,r2,r3=full[0],full[1],full[2]
C1,C2,C3=configs(r1),configs(r2),configs(r3)
print('configs per full row:',len(C1),len(C2),len(C3))
def compat(c,C):
    ok=np.ones(len(C),bool)
    for k in range(5): ok&=pc[C[:,k]&c[k]]==1
    return ok
random.seed(1)
samp=random.sample(range(len(C1)),200)
n2=[];n3=[];n4=[]
C4=configs(full[3])
for i in samp:
    ok2=compat(C1[i],C2); idx=np.nonzero(ok2)[0]; n2.append(len(idx))
    if len(idx):
        j=random.choice(list(idx)); ok3=compat(C1[i],C3)&compat(C2[j],C3); i3=np.nonzero(ok3)[0]; n3.append(len(i3))
        if len(i3):
            k=random.choice(list(i3)); ok4=compat(C1[i],C4)&compat(C2[j],C4)&compat(C3[k],C4); n4.append(int(ok4.sum()))
print('compatible row-2 configs per fixed row-1 config: min/mean/max',min(n2),sum(n2)/len(n2),max(n2))
print('compatible row-3 configs per fixed compatible (row1,row2): min/mean/max',min(n3),sum(n3)/len(n3),max(n3))
print('compatible row-4 configs per fixed compatible triple: min/mean/max',min(n4),sum(n4)/len(n4),max(n4), 'n',len(n4))
by_t={}
for i in samp[:60]:
    by_t.setdefault(int(C1[i][5]),[]).append(int(compat(C1[i],C2).sum()))
print({t:(min(v),max(v)) for t,v in by_t.items()})
