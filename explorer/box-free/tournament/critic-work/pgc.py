# own PG(2,4): points = normalized vectors of GF(4)^3
import itertools
MUL=[[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]]
def norm(v):
    for a in v:
        if a:
            inv=[0,1,3,2][a]; return tuple(MUL[inv][x] for x in v)
pts=sorted({norm(v) for v in itertools.product(range(4),repeat=3) if any(v)})
assert len(pts)==21
def dot(u,v):
    s=0
    for a,b in zip(u,v): s^=MUL[a][b]
    return s
INC=[[int(dot(p,l)==0) for l in pts] for p in pts]  # rows points, cols lines
assert all(sum(r)==5 for r in INC)
def c4free(M):
    n=len(M)
    for i in range(n):
        for k in range(i+1,n):
            if sum(a&b for a,b in zip(M[i],M[k]))>=2: return False
    return True
def sub(P,l,rem=()):
    M=[[INC[r][c] for c in range(21) if c!=l] for r in range(21) if r!=P]
    rows=[r for r in range(21) if r!=P]; cols=[c for c in range(21) if c!=l]
    for (p,L) in rem: 
        assert M[rows.index(p)][cols.index(L)]==1; M[rows.index(p)][cols.index(L)]=0
    return M
def unj(M):
    n=len(M); E=[(i,j) for i in range(n) for j in range(i+1,n) if not any(a&b for a,b in zip(M[i],M[j]))]
    d={}
    for a,b in E: d[a]=d.get(a,0)+1; d[b]=d.get(b,0)+1
    return len(E),sorted(d.values(),reverse=True)
def prof(M):
    T=[list(r) for r in zip(*M)]
    return (sum(map(sum,M)), sorted([5-sum(r) for r in M],reverse=True)[:6], sorted([5-sum(r) for r in T],reverse=True)[:6], unj(M), unj(T))
if __name__=='__main__':
    P=0; l=next(c for c in range(21) if INC[P][c])
    print('flag96',prof(sub(P,l)), c4free(sub(P,l)))
    l2=next(c for c in range(21) if not INC[P][c])
    print('antiflag',prof(sub(P,l2)))
    seen=set()
    for p in range(21):
        for L in range(21):
            if p!=P and L!=l and INC[p][L]:
                pr=prof(sub(P,l,[(p,L)]))
                key=(INC[p][l],INC[P][L])
                if (key,str(pr)) not in seen: seen.add((key,str(pr))); print('flag-inc p on l:%d L thru P:%d'%key, pr)
    # 93 example: PG minus line l and two points a,b on l: rows = lines(20), cols = points (19) + pendant col
    ab=[p for p in range(21) if INC[p][l]][:2]
    rows=[L for L in range(21) if L!=l]; cols=[p for p in range(21) if p not in ab]
    M=[[INC[p][L] for p in cols]+[0] for L in rows]
    r5=next(i for i in range(20) if sum(M[i])==5); M[r5][19]=1
    print('w93: ones',sum(map(sum,M)),'c4free',c4free(M),'max row',max(map(sum,M)), 'rowdegs',sorted(map(sum,M)),'coldegs',sorted(map(sum,zip(*M))))
