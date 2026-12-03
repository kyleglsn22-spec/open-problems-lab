# standard AG(2,4) and its 10 derived planes on the same 16 points (as lists of 20 line bitmasks)
import itertools
MUL=[[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]]
P=[(x,y) for x in range(4) for y in range(4)]; idx={p:i for i,p in enumerate(P)}
def mask(S): 
    m=0
    for p in S: m|=1<<idx[p]
    return m
dirs=[(1,0),(1,1),(1,2),(1,3),(0,1)]   # direction vectors: slope 0,1,w,w^2, vertical  (x,y)+s*(1,m)
def line(p,d): return mask({(p[0]^MUL[s][d[0]],p[1]^MUL[s][d[1]]) for s in range(4)})
STD=[]; CLS=[]
for k,d in enumerate(dirs):
    ls=sorted({line(p,d) for p in P}); assert len(ls)==4; STD+=ls; CLS.append(ls)
def is_plane(L):
    cnt={}
    for l in L:
        pts=[i for i in range(16) if l>>i&1]
        if len(pts)!=4: return False
        for a,b in itertools.combinations(pts,2): cnt[a,b]=cnt.get((a,b),0)+1
    return len(L)==20 and len(cnt)==120 and all(v==1 for v in cnt.values())
assert is_plane(STD)
def derived(D):
    keep=[l for k in range(5) if k not in D for l in CLS[k]]
    d1,d2,d3=[dirs[k] for k in D]
    new=set()
    for s in range(1,4):
        a=(MUL[s][d1[0]],MUL[s][d1[1]])
        for u in range(1,4):
            b=(MUL[u][d2[0]],MUL[u][d2[1]]); c=(a[0]^b[0],a[1]^b[1])
            # c in direction d3?
            if any((MUL[v][d3[0]],MUL[v][d3[1]])==c for v in range(1,4)):
                W=[(0,0),a,b,c]
                for p in P: new.add(mask({(p[0]^w[0],p[1]^w[1]) for w in W}))
    L=keep+sorted(new); assert is_plane(L),(D,len(new)); return L
PLANES=[STD]+[derived(D) for D in itertools.combinations(range(5),3)]
if __name__=='__main__':
    print('planes',len(PLANES),'distinct line sets',len({frozenset(p) for p in PLANES}))
    for i,p in enumerate(PLANES): print(i,'shares',len(set(p)&set(STD)),'lines with standard')
    # pairwise shared lines among derived
    print(sorted({len(set(PLANES[i])&set(PLANES[j])) for i in range(1,11) for j in range(i+1,11)}))
