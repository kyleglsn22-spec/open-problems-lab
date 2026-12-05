from tk import *
import collections, pickle, sys
def ht5_configs(n,t,E):
    masks=[bits(e) for e in E]; Es=[set(e) for e in E]
    T=[b for c in comb(range(n),t) for b in [bits(c)] if all(b&mm for mm in masks)]
    coed=lambda a,b: any(a in e and b in e for e in Es)
    out=[]
    for p,q in comb(range(n),2):
        if coed(p,q): continue
        good=[S for S in T if S>>p&1 or S>>q&1]
        cand=[u for u in range(n) if u not in (p,q) and any(S>>u&1 for S in good)]
        for xs in comb(cand,3):
            if set(xs) in Es: continue
            xm=bits(xs)
            if any(pc(S&xm)>=2 for S in good): continue
            out.append((xs,(p,q)))
    return out,T
if __name__=='__main__':
    res=[]
    for n,m,t,real,q8,E in load():
        if 3*n+m-9*t!=1 or q8!='-' : continue
        cf,T=ht5_configs(n,t,E)
        if cf: res.append((n,m,t,E,cf))
    pickle.dump(res,open('ht5_configs.pkl','wb'))
    c=collections.Counter()
    for n,m,t,E,cf in res: c[n]+=len(cf)
    print(c, collections.Counter(r[0] for r in res))
