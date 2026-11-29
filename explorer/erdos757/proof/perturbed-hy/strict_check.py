# Search small linear F7-free 3-graphs for violations of the perturbed Theorem 6:
#   Good:   17000 tau <= A n + B m + C h
#   Strict: if a leaf exists and no exceptional vertex: 17000 tau + S <= A n + B m + C h
import itertools, sys
A,B,C,S = map(int, sys.argv[1:5]); N = int(sys.argv[5])
tri = list(itertools.combinations(range(N),3))
F7L=[(0,1,2),(0,3,4),(0,5,6),(1,3,5),(2,4,6)]
def tau(E, n):
    for t in range(0, n+1):
        for T in itertools.combinations(range(n), t):
            Ts=set(T)
            if all(Ts & set(e) for e in E): return t
def comps(E):
    par={}
    def f(x):
        while par.setdefault(x,x)!=x: x=par[x]
        return x
    for e in E:
        a=f(e[0])
        for v in e[1:]: par[f(v)]=a
    cs={}
    for e in E: cs.setdefault(f(e[0]),[]).append(e)
    return list(cs.values())
def has_f7(E):
    Es=set(E); V=sorted(set(v for e in E for v in e))
    if len(E)<5: return False
    for S7 in itertools.combinations(V,7):
        sub=[e for e in E if set(e)<=set(S7)]
        if len(sub)<5: continue
        for five in itertools.combinations(sub,5):
            deg={}
            for e in five:
                for v in e: deg[v]=deg.get(v,0)+1
            if len(deg)==7 and sorted(deg.values())==[2,2,2,2,2,2,3]: return True
    return False
def is_H10(E):
    # tight gadget: n=10, m=7, tau=4 connected
    V=set(v for e in E for v in e)
    return len(V)==10 and len(E)==7
worst=None; cnt=0
def rec(i, E, pairs):
    global worst, cnt
    if E:
        cnt+=1
        cs=comps(E)
        if len(cs)==1:
            V=set(v for e in E for v in e); n=len(V); m=len(E)
            deg={}
            for e in E:
                for v in e: deg[v]=deg.get(v,0)+1
            leaf = 1 in deg.values()
            w=A*n+B*m+(C if m==1 else 0)
            t=tau(E,N)
            exc = (m==1) or (is_H10(E) and 17*t==4*n+4*m)
            need = 17000*t + (S if (leaf and not exc) else 0)
            if need > w and not has_f7(E):
                print('VIOLATION', 'n',n,'m',m,'tau',t,'leaf',leaf,'deficit',need-w, E, flush=True)
    for j in range(i, len(tri)):
        e=tri[j]
        ps=[(e[0],e[1]),(e[0],e[2]),(e[1],e[2])]
        if any(p in pairs for p in ps): continue
        # symmetry break: new vertices introduced in order
        V=set(v for f in E for v in f)
        mx=max(V) if V else -1
        if any(v>mx+1+k for k,v in enumerate(sorted(x for x in e if x>mx))): continue
        rec(j+1, E+[e], pairs|set(ps))
rec(0, [], frozenset())
print('done', cnt)
