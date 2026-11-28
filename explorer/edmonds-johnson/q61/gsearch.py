from fractions import Fraction as F
import itertools, random, math, sys, pickle
import numpy as np
from scipy.optimize import linprog

def matrix_from_graph(nv, edges):
    """nv vertices 0..nv-1, vertex 0 = o. edges: list of (p,q,light). Returns X (rows) or None.
    f_p = basis e_p (p>=1), f_0 = 0; v_g = 2^{-light} (f_p - f_q) (times 2 to keep integral: use 2^{1-light})."""
    # vectors scaled by 2: heavy -> 2(f_p-f_q), light -> (f_p-f_q). Scaling all by 2 keeps lattice shape.
    n=nv-1
    vec=[]
    for p,q,lt in edges:
        v=[0]*n
        s=1 if lt else 2
        if p>0: v[p-1]+=s
        if q>0: v[q-1]-=s
        vec.append(v)
    # spanning tree containing all light edges (light edges must be a forest)
    parent=list(range(nv))
    def find(x):
        while parent[x]!=x: parent[x]=parent[parent[x]]; x=parent[x]
        return x
    T=[]
    order=[i for i,e in enumerate(edges) if e[2]]+[i for i,e in enumerate(edges) if not e[2]]
    for i in order:
        p,q,lt=edges[i]
        a,b=find(p),find(q)
        if a==b:
            if lt: return None
            continue
        parent[a]=b; T.append(i)
    if len(T)!=n: return None
    # express other vectors in basis of T vectors: solve B c = v (B columns = tree vectors)
    B=np.array([vec[i] for i in T],float).T
    Binv=np.linalg.inv(B)
    rows=[]
    for i in range(len(edges)):
        if i in T: continue
        cf=Binv@np.array(vec[i],float)
        r=[int(round(x)) for x in cf]
        if max(abs(x-y) for x,y in zip(cf,r))>1e-9: return None
        rows.append(r)
    return rows

def thm(X):
    m=len(X);n=len(X[0])
    for k in range(1,min(m,n)+1):
        for R in itertools.combinations(range(m),k):
            for C in itertools.combinations(range(n),k):
                S=np.array([[X[r][c] for c in C] for r in R],float)
                d=np.linalg.det(S)
                if abs(d)>1e-9:
                    I=np.linalg.inv(S)*2
                    if np.max(np.abs(I-np.round(I)))>1e-6: return False
    return True

def zsearch(X, t, maxz=None, rng=None):
    """search z in (1/t)Z^n frac parts, tight sides slack 1/t, distinct nonzero mod-2 normals; z notin P_I.
    Lemma 3.2 of Del Pia (stated for 1/3) extends to slack 1/t, t in {2,3}: an odd set of tight sides has >= 3
    elements, so its slack sum is >= 3/t >= 1. The z-not-in-P_I test is a floating-point LP."""
    m=len(X); n=len(X[0])
    fr=[F(k,t) for k in range(t)]
    allz=list(itertools.product(fr,repeat=n))
    if rng and maxz and len(allz)>maxz: allz=rng.sample(allz,maxz)
    for z in allz:
        if all(x==0 for x in z): continue
        cand=[]  # (kind, idx, normal mod 2, value)
        vals=[sum(F(a)*x for a,x in zip(r,z)) for r in X]
        tight=[]  # list of (type,i,sign)
        for i,v in enumerate(vals):
            f=v-math.floor(v)
            if f==F(1,t): tight.append(('r',i,-1))   # lower side tight: value - b = 1/t
            elif f==F(t-1,t): tight.append(('r',i,+1))
        for j,v in enumerate(z):
            f=v-math.floor(v)
            if f==F(1,t): tight.append(('c',j,-1))
            elif f==F(t-1,t): tight.append(('c',j,+1))
        def norm2(T):
            if T[0]=='r': return tuple(x%2 for x in X[T[1]])
            e=[0]*n; e[T[1]]=1; return tuple(e)
        groups={}
        for T in tight:
            nm=norm2(T)
            if not any(nm): continue
            groups.setdefault(nm,[]).append(T)
        choices=[g for g in groups.values()]
        for pick in itertools.product(*choices):
            if len(pick)<3: continue
            tset=set(pick)
            # build data
            b=[];c=[];l=[];u=[]
            for i,v in enumerate(vals):
                if ('r',i,-1) in tset: bb=v-F(1,t); b.append(bb); c.append(bb+2)
                elif ('r',i,+1) in tset: cc=v+F(1,t); c.append(cc); b.append(cc-2)
                else: b.append(math.floor(v)-1); c.append(math.ceil(v)+1 if v!=math.floor(v) else v+1)
            for j,v in enumerate(z):
                if ('c',j,-1) in tset: ll=v-F(1,t); l.append(ll); u.append(ll+2)
                elif ('c',j,+1) in tset: uu=v+F(1,t); u.append(uu); l.append(uu-2)
                else: l.append(math.floor(v)-1); u.append(math.ceil(v)+1 if v!=math.floor(v) else v+1)
            b=[int(x) for x in b];c=[int(x) for x in c];l=[int(x) for x in l];u=[int(x) for x in u]
            # check slacks: all other sides slack >= 1 (by construction loose ones >= 1; opposite of tight = 2-1/t)
            pts=[x for x in itertools.product(*[range(l[j],u[j]+1) for j in range(n)])
                 if all(b[i]<=sum(a*tt for a,tt in zip(X[i],x))<=c[i] for i in range(m))]
            if not pts: return (z,b,c,l,u)  # z in P' but P_I empty: also a failure
            P=np.array(pts,float).T
            r=linprog(np.zeros(len(pts)),A_eq=np.vstack([P,np.ones(len(pts))]),b_eq=np.array([float(x) for x in z]+[1.0]),bounds=[(0,None)]*len(pts),method='highs')
            if r.status==2: return (z,b,c,l,u)
    return None
