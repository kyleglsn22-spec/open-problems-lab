import itertools, random, numpy as np
from scipy.optimize import linprog
def kernel_mod2(M):
    # M: list of rows (k vectors of length n) ; find all mu in GF(2)^k with mu^T M = 0
    k=len(M); n=len(M[0])
    # solve M^T mu = 0: matrix n x k
    A=[[M[j][i]%2 for j in range(k)] for i in range(n)]
    piv=[];r=0
    A=[row[:] for row in A]
    for c in range(k):
        p=next((i for i in range(r,n) if A[i][c]),None)
        if p is None: continue
        A[r],A[p]=A[p],A[r]
        for i in range(n):
            if i!=r and A[i][c]: A[i]=[x^y for x,y in zip(A[i],A[r])]
        piv.append(c); r+=1
        if r==n: break
    free=[c for c in range(k) if c not in piv]
    basis=[]
    for f in free:
        v=[0]*k; v[f]=1
        for i,pc in enumerate(piv):
            if A[i][f]: v[pc]=1
        basis.append(v)
    return basis
def sides(A,b,c,l,u):
    n=len(A[0]); S=[]
    for i,r in enumerate(A): S.append((list(r),c[i])); S.append(([-x for x in r],-b[i]))
    for j in range(n):
        e=[0]*n;e[j]=1; S.append((e,u[j])); S.append(([-x for x in e],-l[j]))
    return S
def closure_cuts(S,maxdim=18):
    N=[s[0] for s in S]; basis=kernel_mod2(N)
    if len(basis)>maxdim: return None
    cuts=[]
    for coeffs in itertools.product((0,1),repeat=len(basis)):
        mu=[0]*len(S)
        for cf,v in zip(coeffs,basis):
            if cf: mu=[x^y for x,y in zip(mu,v)]
        if not any(mu): continue
        if sum(m*s[1] for m,s in zip(mu,S))%2==1:
            # mu.s(x)>=1  <=>  sum mu (h - a x) >= 1 <=> (sum mu a) x <= sum mu h - 1
            a=[sum(m*s[0][j] for m,s in zip(mu,S)) for j in range(len(S[0][0]))]
            cuts.append((a,sum(m*s[1] for m,s in zip(mu,S))-1))
    return cuts
def int_points(A,b,c,l,u):
    n=len(A[0])
    return [x for x in itertools.product(*[range(l[j],u[j]+1) for j in range(n)])
            if all(b[i]<=sum(a*t for a,t in zip(A[i],x))<=c[i] for i in range(len(A)))]
def fails_EJ(A,b,c,l,u,ws):
    """Return (w, lpmax, ipmax) witnessing max_{P'} w.x > max_{P_I} w.x, else None. Assumes A THM."""
    S=sides(A,b,c,l,u); cuts=closure_cuts(S)
    if cuts is None: return None
    pts=int_points(A,b,c,l,u)
    G=[s[0] for s in S]+[cu[0] for cu in cuts]; h=[s[1] for s in S]+[cu[1] for cu in cuts]
    G=np.array(G,float); h=np.array(h,float)
    n=len(A[0])
    for w in ws:
        r=linprog(-np.array(w,float),A_ub=G,b_ub=h,bounds=[(None,None)]*n,method='highs')
        if r.status!=0: return None  # P' empty
        lp=-r.fun
        ip=max((sum(a*t for a,t in zip(w,x)) for x in pts),default=-1e9)
        if lp>ip+1e-7: return (w,lp,ip,list(r.x))
    return None
def random_data(A,rng,W=2):
    m=len(A);n=len(A[0])
    l=[rng.randint(-1,0) for _ in range(n)]; u=[x+rng.randint(1,W) for x in l]
    b=[];c=[]
    for i in range(m):
        lo=sum(min(a*l[j],a*u[j]) for j,a in enumerate(A[i])); hi=sum(max(a*l[j],a*u[j]) for j,a in enumerate(A[i]))
        bb=rng.randint(lo,hi); b.append(bb); c.append(min(hi,bb+rng.randint(0,2)))
    return b,c,l,u
def test(A,trials=300,seed=0,W=2):
    rng=random.Random(seed); n=len(A[0])
    ws=[w for w in itertools.product((-1,0,1),repeat=n) if any(w)]
    if n<=4: ws+= [w for w in itertools.product((-2,-1,0,1,2),repeat=n) if any(w) and max(map(abs,w))==2]
    for t in range(trials):
        d=random_data(A,rng,W)
        r=fails_EJ(A,*d,ws)
        if r: return d,r
    return None
if __name__=='__main__':
    A3=[[1,2,0],[1,2,2],[1,0,2]]; A4=[[2,1,1,0],[2,1,0,1],[2,0,1,1]]
    A6=[[0,0,1,-1,0,0],[0,1,1,0,2,0],[0,1,0,1,0,2],[1,0,1,0,2,0],[1,0,0,1,0,2]]
    TU=[[1,1,0],[0,1,1],[1,0,1]]  # odd cycle incidence: rows l1 norm 2 -> EJ holds (Gerards-Schrijver, no odd K4)
    for name,A in [('A3',A3),('A4',A4),('TU-ish',TU),('A6',A6)]:
        print(name,test(A,trials=400))
