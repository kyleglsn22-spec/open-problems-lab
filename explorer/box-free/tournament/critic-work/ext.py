import sys, re, itertools
from planes import PLANES, STD
SL=['E01','E02','E12','F01','F02','F12']
PAT={ (1,1,1):[0,1,2], (1,1,0):[0], (1,0,1):[1], (0,1,1):[2], (0,0,0):[3,4,5], (0,0,1):[3], (0,1,0):[4], (1,0,0):[5] }
def build(combo,cols):
    # cols[c]=(a2,a3,b1,b2,b3)
    lines=[[STD[c] for c in range(20)]]+[[PLANES[combo[k]][cols[c][k]] for c in range(20)] for k in range(5)]
    A=[[[None]*20 for _ in range(16)] for _ in range(3)]
    for c in range(20):
        for p in range(16):
            mem=[lines[s][c]>>p&1 for s in range(6)]
            cand=[pi for pi,sl in PAT.items() if all(mem[s] for s in sl) and sum(mem)==len(sl)]
            assert len(cand)==1,(c,p,mem)
            for s in range(3): A[s][p][c]=cand[0][s]
    return A,lines
def check16(A):
    for (s,t) in ((0,1),(0,2),(1,2)):
        for g in (1,0):
            S=[[int(A[s][r][c]==g and A[t][r][c]==g) for c in range(20)] for r in range(16)]
            assert all(sum(r)==5 for r in S) and all(sum(c)==4 for c in zip(*S))
            assert all(sum(x&y for x,y in zip(S[i],S[j]))==1 for i in range(16) for j in range(i))
def ext_rows(lines,need_const=True,limit=200000):
    # classes per slot: columns partitioned by parallelism
    cls=[]
    for s in range(6):
        rem=list(range(20)); cl=[]
        while rem:
            c=rem[0]; K=[d for d in rem if d==c or not (lines[s][c]&lines[s][d])]
            assert len(K)==4 and all(not(lines[s][a]&lines[s][b]) for a in K for b in K if a!=b)
            cl.append(frozenset(K)); rem=[d for d in rem if d not in K]
        assert len(cl)==5; cls.append(cl)
    out=set()
    for ks in itertools.product(range(5),repeat=6):
        K=[cls[s][ks[s]] for s in range(6)]
        allowed=[]
        ok=True
        for c in range(20):
            al=[pi for pi,sl in PAT.items() if all(c in K[s] for s in sl)]
            if not al: ok=False;break
            allowed.append(al)
        if not ok: continue
        hasconst=any(pi in ((1,1,1),(0,0,0)) for al in allowed for pi in al)
        if need_const and not hasconst: continue
        for row in itertools.product(*allowed):
            nc=sum(pi in ((1,1,1),(0,0,0)) for pi in row)
            if need_const and nc==0: continue
            out.add(row)
            if len(out)>limit: return out,cls
    return out,cls
if __name__=='__main__':
    tot=0; withc=0
    for fn in sys.argv[1:]:
        for line in open(fn):
            if not line.startswith('SOLUTION'): continue
            combo=list(map(int,line.split(':')[0].split()[2:7]))
            cols=[tuple(map(int,m.group(1).split())) for m in re.finditer(r't\d: ([\d ]+)\]',line)]
            ts=[int(x) for x in re.findall(r' t(\d):',line)]
            A,lines=build(combo,cols); check16(A)
            rows,cls=ext_rows(lines)
            tot+=1
            mx=max((sum(pi in ((1,1,1),(0,0,0)) for pi in r) for r in rows),default=0)
            if rows: withc+=1
            print('combo',combo,'t-profile',sorted(ts),'16x20 verified; extension rows with a constant cell:',len(rows),'max constants',mx)
    print('configs',tot,'with a constant-cell 17th row:',withc)
