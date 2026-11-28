import itertools, sys, random, time, pickle
from gsearch import matrix_from_graph, zsearch
from drive import pivot_orbit_canon, closure_early, A3,A4,A6,A6p,A7
T={k:tuple(map(tuple,A)) for k,A in [('A3',A3),('A4',A4),('A6',A6),('A6p',A6p),('A7',A7)]}
known={pivot_orbit_canon(A):nm for nm,A in [('A3',A3),('A4',A4),('A6',A6),('A6p',A6p),('A7',A7)]}
def connected(nv,edges):
    adj={v:set() for v in range(nv)}
    for a,b,_ in edges: adj[a].add(b); adj[b].add(a)
    seen={0};st=[0]
    while st:
        v=st.pop()
        for w in adj[v]:
            if w not in seen: seen.add(w); st.append(w)
    return len(seen)==nv
def splits(nv,H,vs):
    """split each vertex in vs: new vertex, light edge v-new, incident edges partitioned (new side nonempty, >=2 edges on new side)."""
    results=[(nv,[(a,b,0) for a,b in H])]
    for v in vs:
        new=[]
        for nvc,E in results:
            inc=[i for i,(a,b,l) in enumerate(E) if v in (a,b)]
            for r in range(2,len(inc)):
                for S in itertools.combinations(inc,r):
                    E2=[]
                    for i,(a,b,l) in enumerate(E):
                        if i in S: E2.append((nvc if a==v else a, nvc if b==v else b, l))
                        else: E2.append((a,b,l))
                    E2.append((v,nvc,1))
                    new.append((nvc+1,E2))
        results=new
    return results
def canon_graph_key(nv,E):
    return (nv,tuple(sorted(E)))
if __name__=='__main__':
    k=int(sys.argv[1]); nsplit=int(sys.argv[2]); part=int(sys.argv[3]); nparts=int(sys.argv[4])
    pairs=[(a,b) for a in range(k) for b in range(a+1,k)]
    rng=random.Random(part)
    done=set(); t0=time.time(); cnt=0
    for mask in range(1,1<<len(pairs)):
        if mask%nparts!=part: continue
        H=[p for i,p in enumerate(pairs) if mask>>i&1]
        if not connected(k,[(a,b,0) for a,b in H]): continue
        for vs in itertools.combinations(range(1,k),nsplit):
            for nv,E in splits(k,H,vs):
                X=matrix_from_graph(nv,E)
                if not X: continue
                cnt+=1
                r=zsearch(X,3,maxz=800,rng=rng) or zsearch(X,2,maxz=300,rng=rng)
                if not r or r[0]=='emptyPI': continue
                c=pivot_orbit_canon(X)
                if c in done: continue
                done.add(c)
                if c in known: print('KNOWN',known[c],X,flush=True); continue
                hit,ns=closure_early(tuple(map(tuple,X)),T,limit=30000)
                print(round(time.time()-t0),'contains' if hit else 'NEW', hit, ns, nv, E, X, flush=True)
    print('done',cnt,round(time.time()-t0))
