import sys, random, collections, time
from itertools import combinations
from clib import *
def rand_cubic(v, rng, reg=3):
    """random linear 3-graph, every point degree reg; DFS with random order, restart on failure"""
    while True:
        deg=[0]*v; used=set(); E=[]
        ok=True
        while True:
            cand=[x for x in range(v) if deg[x]<reg]
            if not cand: break
            x=min(cand,key=lambda x:(-(deg[x]),rng.random()))
            opts=[(a,b) for a,b in combinations([y for y in cand if y!=x],2)
                  if (min(x,a),max(x,a)) not in used and (min(x,b),max(x,b)) not in used and (a,b) not in used]
            if not opts: ok=False;break
            a,b=rng.choice(opts)
            e=tuple(sorted((x,a,b))); E.append(e)
            for p in combinations(e,2): used.add(p)
            for y in e: deg[y]+=1
        if ok: return E
def connected(v,E):
    adj=collections.defaultdict(set)
    for e in E:
        for a in e: adj[a]|=set(e)
    seen={0}; st=[0]
    while st:
        x=st.pop()
        for y in adj[x]:
            if y not in seen: seen.add(y); st.append(y)
    return len(seen)==v
def inv(v,E):
    L=links(E)
    N={x:set(a for p in L[x] for a in p) for x in range(v)}
    S=[set(e) for e in E]
    col={}
    for x in range(v):
        cn=tuple(sorted(len(N[x]&N[y])*10+(y in N[x]) for y in range(v) if y!=x))
        ins=sum(1 for e in S if e<=N[x])
        col[x]=hash((cn,ins))
    for _ in range(4):
        new={}
        for x in range(v):
            new[x]=hash((col[x],tuple(sorted(tuple(sorted((col[a],col[b]))) for a,b in L[x])),
                         tuple(sorted(col[y] for y in range(v) if y not in N[x] and y!=x))))
        col=new
    return hash(tuple(sorted(col.values())))
if __name__=='__main__':
    v=int(sys.argv[1]); N=int(sys.argv[2]); rng=random.Random(int(sys.argv[3]) if len(sys.argv)>3 else 1)
    bound=(4*v)//9
    seen={}; t0=time.time(); stats=collections.Counter()
    for it in range(N):
        E=rand_cubic(v,rng)
        if not connected(v,E): continue
        k=inv(v,E)
        if k in seen: continue
        f=has_f7(E); q=has_q8(E)
        t=tau(E)
        seen[k]=(f,q,t)
        stats[(f,q,t)]+=1
        if not f and not q and t>bound:
            print('VIOLATION CONF v=%d tau=%d > %d'%(v,t,bound),sorted(E),flush=True)
    print('v',v,'samples',N,'distinct(inv)',len(seen),'bound',bound,'time %.0f'%(time.time()-t0))
    for k in sorted(stats): print('  f7=%s q8=%s tau=%d : %d'%(k+(stats[k],)))
