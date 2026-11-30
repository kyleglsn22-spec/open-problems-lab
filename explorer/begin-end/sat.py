import itertools, sys, time
from pysat.solvers import Cadical153
n=int(sys.argv[1]); al=int(sys.argv[2])
S=list(range(al)); T=list(range(al,n))
var={}
def nv():
    var['_c']=var.get('_c',0)+1; return var['_c']
A={(u,v):nv() for u in range(n) for v in range(n) if u!=v}
E={}
cl=[]
for u,v in itertools.combinations(range(n),2):
    e=nv(); E[(u,v)]=E[(v,u)]=e
    cl+= [[-e,A[u,v],A[v,u]],[e,-A[u,v]],[e,-A[v,u]]]
for s,t in itertools.combinations(S,2): cl+=[[-E[s,t]]]
for Q in itertools.combinations(range(n),al+1): cl.append([E[u,v] for u,v in itertools.combinations(Q,2)])
# blocking odd cycles
ncyc=0
for L in (range(3,n+1,2) if len(sys.argv)<4 else []):
    for Q in itertools.combinations(range(n),L):
        f=Q[0]
        for perm in itertools.permutations(Q[1:]):
            if perm[0]>perm[-1]: continue
            cyc=(f,)+perm; ncyc+=1
            cedges={frozenset((cyc[i],cyc[(i+1)%L])) for i in range(L)}
            chords=[(u,v) for u,v in itertools.combinations(Q,2) if frozenset((u,v)) not in cedges]
            base=[E[u,v] for u,v in chords]
            for i in range(L):
                y0,y1=cyc[i],cyc[(i+1)%L]
                p0=cyc[i-1]; n1=cyc[(i+2)%L]
                for t0 in (0,1):      # 0 source,1 sink
                    for t1 in (0,1):
                        lits=[]
                        def ss(y,nb,t):
                            out=[]
                            for w in nb:
                                if t==0: out+=[A[y,w], -A[w,y]]
                                else: out+=[A[w,y], -A[y,w]]
                            return out
                        lits+=ss(y0,(p0,y1),t0)+ss(y1,(y0,n1),t1)
                        fixed={frozenset((p0,y0)),frozenset((y0,y1)),frozenset((y1,n1))}
                        other=[E[tuple(e)] for e in cedges if e not in fixed]
                        cl.append(base+[-l for l in lits]+[-x for x in other])
print("vars",var['_c'],"clauses",len(cl),"cycles",ncyc,flush=True)
sol=Cadical153(bootstrap_with=cl)
def arc(m,u,v): return m[A[u,v]-1]>0
def find_sbe(m):
    P=[]
    def ext(p):
        P.append(tuple(p))
        for w in T:
            if w not in p and arc(m,p[-1],w): ext(p+[w])
    for t in T: ext([t])
    att={s:[(frozenset(),[])]+[(frozenset(p),[(s,p[0])]+list(zip(p,p[1:]))) for p in P if arc(m,s,p[0])]+[(frozenset(p),list(zip(p,p[1:]))+[(p[-1],s)]) for p in P if arc(m,p[-1],s)] for s in S}
    full=frozenset(T)
    def rec(i,used,arcs):
        if i==len(S): return arcs if used==full else None
        for q,ar in att[S[i]]:
            if not(q&used):
                r=rec(i+1,used|q,arcs+ar)
                if r is not None: return r
        return None
    return rec(0,frozenset(),[])
it=0; t=time.time()
while sol.solve():
    m=sol.get_model(); it+=1
    r=find_sbe(m)
    if r is None:
        print("FOUND after",it,"arcs:",sorted((u,v) for (u,v) in A if arc(m,u,v)),flush=True); break
    sol.add_clause([-A[u,v] for u,v in r])
    if it%2000==0: print(it,round(time.time()-t),flush=True)
else:
    print("UNSAT after",it,"iterations",round(time.time()-t),"s")
