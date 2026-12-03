import sys, time, collections
from tk import *
def covers(n,masks,t):
    out=set()
    def rec(S,size):
        for mm in masks:
            if not mm&S:
                if size==t: return
                x=mm
                while x:
                    b=x&-x; x^=b
                    rec(S|b,size+1)
                return
        # all covered; pad
        if size==t: out.add(S)
        else:
            pass
    rec(0,0)
    # pad smaller covers (none exist if t=tau)
    return list(out)
def run(path,start,limit,tlimit):
    t0=time.time(); stat=collections.Counter(); k=0
    for l in open(path):
        if not l.startswith('C '): continue
        k+=1
        if k<=start: continue
        if k>start+limit or time.time()-t0>tlimit: break
        a=l.split(); n,m=int(a[1]),int(a[2]); E=[tuple(map(int,x.split('.'))) for x in a[3:]]
        if has_q8(E): stat['q8']+=1; continue
        t=9; masks=[bits(e) for e in E]; Es=[set(e) for e in E]
        T=covers(n,masks,t)
        if not T: stat['tau!=9']+=1; continue
        co=set()
        for e in E:
            for p in comb(sorted(e),2): co.add(p)
        ncfg=0
        for p,q in comb(range(n),2):
            if (p,q) in co: continue
            good=[S for S in T if S>>p&1 or S>>q&1]
            inn=0
            for S in good: inn|=S
            cand=[u for u in range(n) if u not in (p,q) and inn>>u&1]
            if len(cand)<3: continue
            pairbad=set()
            for S in good:
                pts=[u for u in cand if S>>u&1]
                for pr in comb(pts,2): pairbad.add(pr)
            for xs in comb(cand,3):
                if any(pr in pairbad for pr in comb(xs,2)): continue
                if set(xs) in Es: continue
                ncfg+=1
                five=bits(xs)|1<<p|1<<q
                rest=[u for u in range(n) if not five>>u&1]
                Z=None
                for r in range(0,9):
                    for c in comb(rest,r):
                        S=five|bits(c)
                        if sum(1 for mm in masks if mm&S==mm)>=pc(S)-2: Z=S;break
                    if Z: break
                if not Z: stat['no tight hull <=13']+=1; continue
                Zp=[u for u in range(n) if Z>>u&1]; zm=[mm for mm in masks if mm&Z==mm]
                tz,TZ=min_trans(zm,Zp)
                goodZ=[S for S in TZ if S>>p&1 or S>>q&1]; xm=bits(xs)
                loc=all(any(S>>x&1 for S in goodZ) for x in xs) and not any(pc(S&xm)>=2 for S in goodZ)
                Y=[u for u in range(n) if not Z>>u&1]; ym=[mm for mm in masks if mm&~Z]
                i=t-tz; selfc=any(all(bits(c)&mm for mm in ym) for c in comb(Y,i))
                stat[('|Z|',pc(Z),'tauZ',tz,'localizes',loc,'|Y|',len(Y),'e(Y)',len(ym),'i',i,'self-covering',selfc)]+=1
        stat['classes with HT5' if ncfg else 'classes without']+=1
    print('classes read',k-1-start,'sec',int(time.time()-t0))
    for kk in sorted(stat,key=str): print(kk,stat[kk])
run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4]))
