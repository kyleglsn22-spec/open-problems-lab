import networkx as nx, itertools, sys, time
STATES=(1,2,3)
def odd_induced_cycles(n, adj):
    cyc=set(); res=[]
    # enumerate simple cycles via DFS from smallest vertex
    def dfs(start, path, seen):
        u=path[-1]
        for w in adj[u]:
            if w==start and len(path)>=3:
                L=len(path)
                if L%2==1:
                    key=frozenset(path)
                    # induced: no chords
                    ok=all((path[(i+1)%L] in adj[path[i]]) for i in range(L))
                    chords=sum(1 for a,b in itertools.combinations(path,2) if b in adj[a])
                    if chords==L and key not in cyc:
                        cyc.add(key); res.append(tuple(path))
            elif w>start and w not in seen:
                dfs(start, path+[w], seen|{w})
    for s in range(n): dfs(s,[s],{s})
    return res
def stable_sets(n, adj):
    out=[]
    for mask in range(1<<n):
        vs=[i for i in range(n) if mask>>i&1]
        if all(b not in adj[a] for a,b in itertools.combinations(vs,2)): out.append(vs)
    a=max(len(s) for s in out)
    return a,[s for s in out if len(s)==a]
def arc(st, u, v):  # is there arc u->v
    a,b=(u,v) if u<v else (v,u)
    s=st.get((a,b),0)
    if s==3: return True
    if s==1: return u<v
    if s==2: return u>v
    return False
def paths_of(T, st):
    # all directed paths (as tuples) inside T, including length 1
    res=[]
    def ext(p):
        res.append(tuple(p))
        for w in T:
            if w not in p and arc(st,p[-1],w): ext(p+[w])
    for t in T: ext([t])
    return res
def has_sbe(n, S, st):
    T=[v for v in range(n) if v not in S]
    P=paths_of(T,st)
    # each s gets either empty or a path p with s->p[0] or p[-1]->s
    att={s:[frozenset()]+[frozenset(p) for p in P if arc(st,s,p[0]) or arc(st,p[-1],s)] for s in S}
    full=frozenset(T)
    def rec(i, used):
        if i==len(S): return used==full
        for q in att[S[i]]:
            if not (q & used) and rec(i+1, used|q): return True
        return False
    return rec(0, frozenset())
def blocking(cyc, st):
    L=len(cyc)
    ss=[]
    for i in range(L):
        y=cyc[i]; a=cyc[i-1]; b=cyc[(i+1)%L]
        out_a=arc(st,y,a) and not arc(st,a,y); in_a=arc(st,a,y) and not arc(st,y,a)
        out_b=arc(st,y,b) and not arc(st,b,y); in_b=arc(st,b,y) and not arc(st,y,b)
        ss.append((out_a and out_b) or (in_a and in_b))
    return any(ss[i] and ss[(i+1)%L] for i in range(L))
def search(G, nlimit=None):
    n=G.number_of_nodes(); adj={u:set(G[u]) for u in G}
    alpha,maxS=stable_sets(n,adj)
    cycles=odd_induced_cycles(n,adj)
    edges=sorted(tuple(sorted(e)) for e in G.edges())
    # order edges: greedy by cycles completion
    order=[]; rem=set(edges)
    while rem:
        best=max(rem,key=lambda e: sum(1 for c in cycles if e in {tuple(sorted((c[i],c[(i+1)%len(c)]))) for i in range(len(c))} and all(tuple(sorted((c[i],c[(i+1)%len(c)]))) in set(order)|{e} for i in range(len(c)))))
        order.append(best); rem.remove(best)
    cedges=[ {tuple(sorted((c[i],c[(i+1)%len(c)]))) for i in range(len(c))} for c in cycles]
    check_at={}
    for ci,ce in enumerate(cedges):
        k=max(order.index(e) for e in ce); check_at.setdefault(k,[]).append(ci)
    found=[]
    st={}
    def rec(k):
        if k==len(order):
            for S in maxS:
                if not has_sbe(n,S,st):
                    found.append((dict(st),S)); return True
            return False
        e=order[k]
        for s in STATES:
            st[e]=s
            if all(not blocking(cycles[ci],st) for ci in check_at.get(k,[])):
                if rec(k+1): return True
        del st[e]
        return False
    rec(0)
    return alpha, found
if __name__=="__main__":
    t=time.time(); cnt=0
    for G in nx.graph_atlas_g():
        n=G.number_of_nodes()
        if n<int(sys.argv[1]) or not nx.is_connected(G): continue
        adj={u:set(G[u]) for u in G}
        a,_=stable_sets(n,adj)
        if a<3 or 2*a>=n: continue
        cnt+=1
        al,f=search(G)
        if f:
            print("FOUND", n, sorted(G.edges()), f[0]); sys.stdout.flush(); break
    print("graphs tried", cnt, time.time()-t)
