import random, sys, pickle, itertools, time
from gsearch import matrix_from_graph, thm, zsearch
import sys; sys.path.insert(0, "..")
from minors2 import canon
from minors import ops
from minors2 import closure, canon as _c
def closure_early(A0,targets,limit=20000):
    tc={_c(v):k for k,v in targets.items()}
    seen={_c(A0)}; stack=[A0]
    if _c(A0) in tc: return [tc[_c(A0)]],1
    while stack:
        X=stack.pop()
        for Y in ops(X):
            if Y and len(Y[0])==0: Y=()
            if not Y: continue
            c=_c(Y)
            if c in tc: return [tc[c]],len(seen)
            if c not in seen:
                seen.add(c); stack.append(Y)
        if len(seen)>limit: return ['LIMIT'],len(seen)
    return [],len(seen)

def pivots(X):
    m=len(X); n=len(X[0]); out=[]
    for i in range(m):
        for j in range(n):
            if X[i][j] in (1,-1):
                Y=[list(r) for r in X]
                if X[i][j]==-1: Y[i]=[-x for x in Y[i]]
                Z=[r[:] for r in Y]; Z[i][j]=-1
                for r in range(m):
                    if r==i: continue
                    for c in range(n):
                        if c!=j: Z[r][c]=Y[r][c]-Y[r][j]*Y[i][c]
                out.append(tuple(tuple(r) for r in Z))
    return out
def pivot_orbit_canon(X):
    X=tuple(tuple(r) for r in X)
    seen={canon(X)}; stack=[X]; best=canon(X)
    while stack:
        Y=stack.pop()
        for Z in pivots(Y):
            c=canon(Z)
            if c not in seen:
                seen.add(c); stack.append(Z); best=min(best,c)
        if len(seen)>5000: break
    return best
def fails(X,rng):
    for t in (3,2):
        r=zsearch(X,t,maxz=400,rng=rng)
        if r and r[0]!='emptyPI': return (t,)+tuple(r)
    return None
def contract(nv,edges,k):
    p,q,lt=edges[k]
    if p==q: return None
    if q==0: p,q=q,p
    # merge q into p
    mp=lambda x: p if x==q else x
    ne=[(mp(a),mp(b),l) for i,(a,b,l) in enumerate(edges) if i!=k]
    ne=[e for e in ne if e[0]!=e[1]]
    # relabel to 0..nv-2
    verts=sorted(set(range(nv))-{q})
    ix={v:i for i,v in enumerate(verts)}
    return nv-1,[(ix[a],ix[b],l) for a,b,l in ne]
def minimize(nv,edges,rng):
    changed=True
    while changed:
        changed=False
        cands=[]
        for k in range(len(edges)):
            cands.append((nv,edges[:k]+edges[k+1:]))
            c=contract(nv,edges,k)
            if c: cands.append(c)
        rng.shuffle(cands)
        for nv2,e2 in cands:
            X=matrix_from_graph(nv2,e2)
            if not X or len(X)==0: continue
            if fails(X,rng):
                nv,edges=nv2,e2; changed=True; break
    return nv,edges
def rand_graph(rng):
    nv=rng.randint(5,8)
    edges=[]
    for v in range(1,nv): edges.append((rng.randrange(v),v,0))
    extra=rng.randint(2,8)
    allpairs=[(a,b) for a in range(nv) for b in range(a+1,nv)]
    for _ in range(extra):
        a,b=rng.choice(allpairs); edges.append((a,b,0))
    nl=rng.randint(2,4)
    tree=list(range(nv-1)); rng.shuffle(tree)
    for k in tree[:nl]:
        a,b,_=edges[k]; edges[k]=(a,b,1)
    lights=[e for e in edges if e[2]]
    ends=set(lights[0][:2])
    for e in lights[1:]: ends&=set(e[:2])
    if ends: return None
    return nv,edges
A3=[[1,2,0],[1,2,2],[1,0,2]]; A4=[[2,1,1,0],[2,1,0,1],[2,0,1,1]]
A6=[[0,0,1,-1,0,0],[0,1,1,0,2,0],[0,1,0,1,0,2],[1,0,1,0,2,0],[1,0,0,1,0,2]]
A6p=[[0,0,1,1,0,0],[0,1,1,0,2,0],[0,1,0,1,0,2],[1,0,1,0,2,0],[1,0,0,1,0,2]]
A7=[[0,0,1,-1,2,-2,2],[0,1,1,0,2,0,0],[0,1,0,1,0,2,0],[1,0,1,0,2,0,0],[1,0,0,1,0,2,0]]
if __name__=='__main__':
    seed=int(sys.argv[1]); N=int(sys.argv[2]); rng=random.Random(seed)
    known={pivot_orbit_canon(A):nm for nm,A in [('A3',A3),('A4',A4),('A6',A6),('A6p',A6p),('A7',A7)]}
    found={}
    t0=time.time()
    for it in range(N):
        g=rand_graph(rng)
        if not g: continue
        X=matrix_from_graph(*g)
        if not X: continue
        if not fails(X,rng): continue
        nv,e=minimize(*g,rng)
        X=matrix_from_graph(nv,e)
        c=pivot_orbit_canon(X)
        if c in found: continue
        nm=known.get(c)
        if nm is None:
            T={k:tuple(map(tuple,A)) for k,A in [('A3',A3),('A4',A4),('A6',A6),('A6p',A6p),('A7',A7)]}
            hit,ns=closure_early(tuple(map(tuple,X)),T)
            nm=('UNDETERMINED (closure limit)' if hit==['LIMIT'] else 'contains:'+','.join(hit)) if hit else 'NEW (no known minor)'
        found[c]=(nm,nv,e,X)
        print(it,round(time.time()-t0),nm,nv,e,X,flush=True)
    pickle.dump(found,open(f'found_{seed}.pkl','wb'))
