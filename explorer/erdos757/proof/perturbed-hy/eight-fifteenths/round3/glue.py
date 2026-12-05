import json, itertools, sys, collections
import os; sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..')); from hg import tau, f7free, linear, no3reg

def info(E):
    V=sorted(set(v for e in E for v in e)); n=len(V); m=len(E)
    return n,m,4*n+3*m-15*tau(E,max(V)+1)
comps=[c for f in sys.argv[2:] for c in json.load(open(f))]
C=[]
for E in comps:
    n,m,s=info(E); C.append((n,s,[tuple(e) for e in E]))
N=int(sys.argv[1])  # target n of G (so F has N-1 points)
def has3reg(E):
    core=[tuple(e) for e in no3reg(E)]
    if not core: return False
    for r in range(1,len(core)+1):
        for S in itertools.combinations(core,r):
            d=collections.Counter(v for e in S for v in e)
            if all(x==3 for x in d.values()): return True
    return False
found=set(); cnt=0
idx=range(len(C))
def multisets(rem, slack, start, cur):
    if rem==0:
        if slack==0: yield list(cur)
        return
    for i in range(start,len(C)):
        n,s,_=C[i]
        if n<=rem and s<=slack:
            cur.append(i); yield from multisets(rem-n,slack-s,i,cur); cur.pop()
for ms in multisets(N-1,2,0,[]):
    if len(ms)>6: continue
    F=[]; off=0; compof={}
    for i in ms:
        n,s,E=C[i]; Vs=sorted(set(v for e in E for v in e)); mp={v:off+k for k,v in enumerate(Vs)}
        for e in E: F.append(tuple(sorted(mp[v] for v in e)))
        for v in mp.values(): compof[v]=len(compof) and None
        for v in mp.values(): compof[v]=ms.index(i) if False else off
        off+=n
    deg=collections.Counter(v for e in F for v in e)
    V=list(range(off)); X=off
    leaves=[v for v in V if deg[v]==1]
    if len(leaves)>6: continue
    cand=[v for v in V if deg[v]<=2]
    pairs=[(a,b) for a,b in itertools.combinations(cand,2) if not any(a in e and b in e for e in F)]
    for P in itertools.combinations(pairs,3):
        pts=[v for p in P for v in p]
        if len(set(pts))<6: continue
        if any(l not in pts for l in leaves): continue
        if len(set(compof[v] for v in pts))<len(ms): continue
        G=F+[tuple(sorted((X,)+p)) for p in P]
        cnt+=1
        n=off+1; m=len(G)
        if (4*n+3*m)%15: continue
        if 15*tau(G,n)!=4*n+3*m: continue
        if not f7free(G) or has3reg(G): continue
        key=tuple(sorted(collections.Counter(v for e in G for v in e).values()))
        found.add((tuple(C[i][0] for i in ms),key,str(sorted(G))))
print("gluings",cnt,"tight K found",len(found))
for f in sorted(found)[:20]: print(f)
