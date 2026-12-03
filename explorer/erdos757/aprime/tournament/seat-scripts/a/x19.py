from tk import *
import pickle, collections
res=pickle.load(open('ht5_configs.pkl','rb'))
stat=collections.Counter()
def closure(masks,S):
    # smallest tight set containing S if S within a tight set: brute force by growing: add edges meeting S in >=2 pts
    ch=True
    while ch:
        ch=False
        for mm in masks:
            if pc(mm&S)>=2 and mm&S!=mm: S|=mm; ch=True
    return S
def minimal_tight_containing(masks,n,f):
    best=None
    pts=[u for u in range(n) if not f>>u&1]
    for r in range(0,len(pts)+1):
        for c in comb(pts,r):
            S=f|bits(c)
            if sum(1 for mm in masks if mm&S==mm)>=pc(S)-2: return S
    return None
first=True
for n,m,t,E,cf in res:
    if n!=19: continue
    masks=[bits(e) for e in E]; Es=[set(e) for e in E]
    T=[b for c in comb(range(n),t) for b in [bits(c)] if all(b&mm for mm in masks)]
    for xs,(p,q) in cf:
        five=bits(xs)|1<<p|1<<q
        Z=minimal_tight_containing(masks,n,five)
        Zpts=[u for u in range(n) if Z>>u&1]
        zm=[mm for mm in masks if mm&Z==mm]
        tz,TZ=min_trans(zm,Zpts)
        # localization: HT5 in Z?
        goodZ=[S for S in TZ if S>>p&1 or S>>q&1]
        xm=bits(xs)
        loc=all(any(S>>x&1 for S in goodZ) for x in xs) and not any(pc(S&xm)>=2 for S in goodZ)
        # restriction of min transversals of M to Z sizes
        rs=collections.Counter(pc(S&Z) for S in T)
        stat[('|Z|',pc(Z),'tauZ',tz,'HT5 localizes',loc,'|T∩Z| sizes',tuple(sorted(rs)))]+=1
        # all 6 hard triples: minimal tight set sizes
        sizes=[]
        for a,b in comb(xs,2):
            for r in (p,q):
                S=minimal_tight_containing(masks,n,bits((a,b,r)))
                sizes.append(pc(S) if S else 0)
        stat[('hard triple hull sizes',tuple(sorted(sizes)))]+=1
        # pair hulls among five
        ps=[]
        for a,b in comb(list(xs)+[p,q],2):
            S=minimal_tight_containing(masks,n,bits((a,b)))
            ps.append(pc(S))
        stat[('pair hull sizes',tuple(sorted(ps)))]+=1
        # proper tight subsets of Z (flats inside), sizes>=4
        sub=[S for S in tight_sets(zm,Zpts,4) if S!=Z]
        stat[('proper tight subsets of Z sizes',tuple(sorted(collections.Counter(pc(S) for S in sub).items())))]+=1
        if first:
            first=False; print('example',E,xs,p,q,'Z',Zpts)
for k in sorted(stat,key=str): print(k,stat[k])
