import itertools, random, sys
exec(open('combo.py').read().split('G1=gadget')[0])
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 0)
pairs=[]
for l in range(5):
 for a in F7L[l]:
  for b in F7L[l]:
   if a==b: continue
   G=gadget(l,a,b)
   for f in G:
    if not f&{7,8,9}: pairs.append((l,a,b,f))
worst=None; n=0; tries=0
while n<int(sys.argv[2]) if len(sys.argv)>2 else n<1500:
    tries+=1
    l,a,b,f=random.choice(pairs); G=gadget(l,a,b)
    deg={v:sum(v in e for e in G) for v in range(10)}
    x=50
    in2=[v for v in range(10) if v not in f and deg[v]==2 and v!=7]
    # x-edges: {7,x,w}, {x,p,q}, {x,s,t}; each of w,p,q,s,t is an outside vertex 11..15 or (rarely) an inner deg-2 vertex
    pool=[11,12,13,14,15]
    def pick(): return random.choice(in2) if (in2 and random.random()<0.2) else None
    w=pick() or 11; p=pick() or 12; s=pick() or 14
    E=list(G)+[frozenset({7,x,w}),frozenset({x,p,13}),frozenset({x,s,15})]
    if any(len(e&g)>1 for e,g in itertools.combinations(E,2)): continue
    D={}
    for e in E:
        for v in e: D[v]=D.get(v,0)+1
    if max(D.values())>3: continue
    U=[v for v in sorted(D) if v>=10 and v!=x]+[v for v in f]
    need={v:3-D[v] for v in U if 3-D[v]>0}
    # build outer edges: random triples from U-needers + fresh, with identifications
    fresh=1000; ok=True; guard=0
    while any(need.values()) and guard<50:
        guard+=1
        cands=[v for v in need if need[v]>0]
        k=random.choice([1,1,2,2,3])
        k=min(k,len(cands))
        chosen=random.sample(cands,k)
        e=set(chosen)
        while len(e)<3: e.add(fresh); fresh+=1
        e=frozenset(e)
        if any(len(e&g)>1 for g in E): continue
        E.append(e)
        for v in chosen: need[v]-=1
    if any(need.values()): continue
    if any(len(e&g)>1 for e,g in itertools.combinations(E,2)): continue
    keep=set(range(1000,fresh))
    cand=list(range(10))+[x]+[v for v in range(11,16) if v in D]
    bd=best_del(E,keep,cand,6); n+=1
    if worst is None or bd[0]<worst[0]:
        worst=(bd[0],bd[1],(l,a,b,tuple(sorted(f))),sorted(tuple(sorted(e)) for e in E[len(G):]))
        print(worst,flush=True)
print('configs',n,'worst',worst[0])
