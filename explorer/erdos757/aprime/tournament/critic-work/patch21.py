import sys, time, collections
from itertools import combinations as comb
from clib import has_q8, has_f7
from addedges import all_min_transversals
path='/mnt/project-files/erdos757/ht5-21-cells/cell_21_19_9_D5.txt'
start,limit,tl=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3])
t0=time.time(); stat=collections.Counter(); k=0; done=0
def cheap_patch(n,E,five):
    """any (Y,I): I subset Y, Y disjoint from five, I meets all edges meeting Y, 9|I|<=3|Y|+e(Y). Y=A(I)-five is optimal."""
    rest=[u for u in range(n) if u not in five]; best=None
    for r in range(1,6):
        for I in comb(rest,r):
            Is=set(I)
            unmet=set()
            for e in E:
                if not Is&set(e): unmet|=set(e)
            Y=[u for u in rest if u not in unmet]
            eY=sum(1 for e in E if set(e)&set(Y))
            if 9*r<=3*len(Y)+eY: return (len(Y),eY,r)
    return None
for l in open(path):
    if not l.startswith('C '): continue
    k+=1
    if k<=start: continue
    if k>start+limit or time.time()-t0>tl: break
    a=l.split(); n=int(a[1]); E=[tuple(map(int,x.split('.'))) for x in a[3:]]
    done+=1
    if has_q8(E) or has_f7(E): stat['q8/f7']+=1; continue
    T=all_min_transversals(n,E,9)
    if not T: stat['tau!=9']+=1; continue
    co=set(p for e in E for p in comb(sorted(e),2)); Es=[set(e) for e in E]; ncfg=0
    for p,q in comb(range(n),2):
        if (p,q) in co: continue
        good=[S for S in T if S>>p&1 or S>>q&1]
        inn=0
        for S in good: inn|=S
        cand=[u for u in range(n) if u not in (p,q) and inn>>u&1]
        if len(cand)<3: continue
        bad=set()
        for S in good:
            pts=[u for u in cand if S>>u&1]
            for pr in comb(pts,2): bad.add(pr)
        for xs in comb(cand,3):
            if any(pr in bad for pr in comb(xs,2)) or set(xs) in Es: continue
            ncfg+=1
            cp=cheap_patch(n,E,set(xs)|{p,q})
            stat[('patch (|Y|,e(Y),|I|)',cp)]+=1
            if cp is None: print('NO CHEAP PATCH: class',k,'five',xs,p,q,E,flush=True)
    stat['classes with HT5' if ncfg else 'classes without']+=1
print('start',start,'classes read',done,'sec',int(time.time()-t0))
for kk in sorted(stat,key=str): print('  ',kk,stat[kk])
