"""ATOM3.md section 11, addendum: for every HT5 configuration in the (19,16,8) Q8-free classes of the near-tight
catalogue, take a 12-point tight set Z containing x1, x2, x3, p, q and report tau(Z), slack(Z) and the number of
edges of M leaving Z. usage: python3 atom3_ht5_cut.py NEAR_TIGHT_LOG.gz"""
import sys
if len(sys.argv) < 2: sys.exit(__doc__)
import gzip, itertools, collections
path=sys.argv[1]
def tau(n,masks,verts):
    vs=list(verts)
    for k in range(len(vs)+1):
        for c in itertools.combinations(vs,k):
            b=sum(1<<v for v in c)
            if all(b&m for m in masks): return k
stat=collections.Counter()
for l in gzip.open(path,'rt'):
    if not l.startswith('CLASS'): continue
    a=l.replace('(','').replace(')','').replace(',','').split()
    n,m,t=map(int,a[1:4])
    if (n,m,t)!=(19,16,8) or a[6]!='-': continue
    E=[tuple(map(int,x.split('.'))) for x in a if x.count('.')==2]
    masks=[sum(1<<u for u in e) for e in E]
    T=[b for c in itertools.combinations(range(n),t) for b in [sum(1<<u for u in c)] if all(b&mm for mm in masks)]
    Es=[set(e) for e in E]
    coed=lambda x,y: any(x in e and y in e for e in Es)
    for p,q in itertools.combinations(range(n),2):
        if coed(p,q): continue
        good=[S for S in T if S>>p&1 or S>>q&1]
        cand=[u for u in range(n) if u not in (p,q) and any(S>>u&1 for S in good)]
        for xs in itertools.combinations(cand,3):
            if set(xs) in Es: continue
            xm=sum(1<<u for u in xs)
            if any(bin(S&xm).count('1')>=2 for S in good): continue
            five=xs+(p,q); f=sum(1<<u for u in five); rest=[u for u in range(n) if not f>>u&1]
            done=False
            for c in itertools.combinations(rest,7):
                S=f|sum(1<<u for u in c)
                inner=[mm for mm in masks if mm&S==mm]
                if len(inner)>=10:
                    tz=tau(n,inner,[u for u in range(n) if S>>u&1])
                    # outside: edges leaving Z, and how many outside points
                    out=[e for e in E if 0<len(set(e)&{u for u in range(n) if S>>u&1})<3]
                    stat[('tauZ',tz,'slackZ',36+len(inner)-9*tz,'cutEdges',len(out))]+=1
                    done=True; break
print(stat)
