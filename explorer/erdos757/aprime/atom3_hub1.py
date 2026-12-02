"""Hub degree 1 in the EDGE3 star case (ATOM3.md section 10): structure of M = B - y in the block cases."""
import sys, os, itertools
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'slack')); import blocks
def mts(V,E,t=None):
    V=sorted(V)
    for k in range(len(V)+1):
        out=[set(T) for T in itertools.combinations(V,k) if all(set(T)&e for e in E)]
        if out: return k,out
for name,A in blocks.BLOCKS.items():
    if name=='MT': continue
    E=[frozenset(e) for e in blocks.aps(A)]; V=set().union(*E)
    deg={v:sum(v in e for e in E) for v in V}
    for g in E:
        if not all(deg[x]==2 for x in g): continue
        links=[[f for f in E if k in f and f!=g][0] for k in sorted(g)]
        y=(set.intersection(*map(set,links))-g).pop()
        xs=[list(f-{k,y})[0] for f,k in zip(links,sorted(g))]
        BV=V-g; BE=[e for e in E if not (e&g)]
        yb=[e for e in BE if y in e]
        if len(yb)!=1: print(name,sorted(g),'hub deg in B',len(yb)); continue
        p,q=sorted(yb[0]-{y})
        MV=BV-{y}; ME=[e for e in BE if y not in e]
        t,T=mts(MV,ME)
        d=[sum(x in e for e in ME) for x in xs]
        e2=sum(1 for i,j in itertools.combinations(range(3),2) if any({xs[i],xs[j]}<=e for e in ME))
        co=[ (i,j) for i,j in itertools.combinations(range(3),2) if any({xs[i],xs[j]}<=S for S in T)]
        copq=any({p,q}<=S for S in T)
        print(name,sorted(g),'y',y,'d(x)',d,'d(p),d(q)',sum(p in e for e in ME),sum(q in e for e in ME),'e2',e2,'x-pairs co-opt in M',co,'p,q co-opt',copq,'|M|',len(MV),'tauM',t)
