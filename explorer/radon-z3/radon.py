"""Count integral Radon points of a finite set X in Z^3 (exact integer arithmetic).
p is an integral Radon point iff two DISJOINT subsets S,T of X (|S|,|T|<=4, Caratheodory) both have p in their hull.
X is Radon-free iff the count is 0 (this also forces convex position)."""
import numpy as np, itertools, sys, random, math, json
def cross(u,v): return np.stack([u[...,1]*v[...,2]-u[...,2]*v[...,1],u[...,2]*v[...,0]-u[...,0]*v[...,2],u[...,0]*v[...,1]-u[...,1]*v[...,0]],-1)
def dot(u,v): return (u*v).sum(-1)
def det3(u,v,w): return dot(u,cross(v,w))
def lattice_box(X):
    lo=X.min(0); hi=X.max(0)
    g=np.mgrid[lo[0]:hi[0]+1,lo[1]:hi[1]+1,lo[2]:hi[2]+1].reshape(3,-1).T
    return g
def contain_masks(X,P):
    """returns list of (bitmask, bool array over P) for nondegenerate simplices containing points."""
    n=len(X); out=[]
    for i in range(n):
        out.append((1<<i, (P==X[i]).all(1)))
    for i,j in itertools.combinations(range(n),2):
        a,b=X[i],X[j]; d=b-a; q=P-a
        c=(cross(q,d[None,:])==0).all(1); t=q@d
        out.append(((1<<i)|(1<<j), c&(t>=0)&(t<=d@d)))
    for i,j,k in itertools.combinations(range(n),3):
        a,b,c_=X[i],X[j],X[k]; nrm=np.cross(b-a,c_-a)
        if not nrm.any(): continue
        cop=(P-a)@nrm==0
        s1=cross(np.broadcast_to(b-a,P.shape),P-a)@nrm>=0
        s2=cross(np.broadcast_to(c_-b,P.shape),P-b)@nrm>=0
        s3=cross(np.broadcast_to(a-c_,P.shape),P-c_)@nrm>=0
        out.append(((1<<i)|(1<<j)|(1<<k), cop&s1&s2&s3))
    for i,j,k,l in itertools.combinations(range(n),4):
        a,b,c_,d=X[i],X[j],X[k],X[l]
        D=int(np.dot(b-a,np.cross(c_-a,d-a)))
        if D==0: continue
        sg=1 if D>0 else -1
        q=P-a
        l1=det3(q,np.broadcast_to(c_-a,P.shape),np.broadcast_to(d-a,P.shape))*sg
        l2=det3(np.broadcast_to(b-a,P.shape),q,np.broadcast_to(d-a,P.shape))*sg
        l3=det3(np.broadcast_to(b-a,P.shape),np.broadcast_to(c_-a,P.shape),q)*sg
        ok=(l1>=0)&(l2>=0)&(l3>=0)&(l1+l2+l3<=abs(D))
        out.append(((1<<i)|(1<<j)|(1<<k)|(1<<l), ok))
    return out
def radon_points(X):
    X=np.asarray(X,dtype=np.int64); P=lattice_box(X)
    cm=contain_masks(X,P)
    masks=np.array([m for m,_ in cm],dtype=np.int64); C=np.stack([c for _,c in cm],1)  # P x S
    bad=[]
    for pi in np.nonzero(C.any(1))[0]:
        ms=masks[C[pi]]
        # disjoint pair?
        if len(ms)<2: continue
        A=ms[:,None]&ms[None,:]
        if (A==0).any(): bad.append(tuple(P[pi]))
    return bad
if __name__=="__main__":
    X=json.load(open(sys.argv[1])); b=radon_points(X); print(len(b),b[:10])
