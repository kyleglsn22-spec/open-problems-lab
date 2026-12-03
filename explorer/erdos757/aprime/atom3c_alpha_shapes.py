"""757-70 (ATOM3C section 10): shape counts for triangles of x's on slack-5 M' (class list from make_classes_pkl.py 12).
Filters: (a) per x; strong (b+) per pair of x's (the (t+1)-transversals meeting the four pairs cover every point of M');
six distinct pairs. Reports rotating triangle (ROT) or not, and whether (c) holds. Usage: python3 atom3c_alpha_shapes.py cl12.pkl
Second part: (a) + (c) only (no (b)), shape of every surviving triple. Data, not a proof."""
import pickle, sys, itertools, collections
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from aprime_core import alpha
cl=pickle.load(open(sys.argv[1],"rb"))
def msk(s):
    m=0
    for v in s: m|=1<<v
    return m
def rot(X):
    for ch in itertools.product([0,1],repeat=3):
        A=[X[l][ch[l]] for l in range(3)]; B=[X[l][1-ch[l]] for l in range(3)]
        U=A[0]|A[1]|A[2]
        if bin(U).count('1')==3 and all(A[l]!=A[m] for l in range(3) for m in range(l)) and all((U&~A[l])&B[l] for l in range(3)): return True
    return False
tot=collections.Counter()
for n,E in cl:
    t=n-alpha(n,E); s=3*n+len(E)-9*t
    if s!=5: continue
    em=[msk(e) for e in E]
    T0=[];T1=[]
    for k,L in ((t,T0),(t+1,T1)):
        for T in itertools.combinations(range(n),k):
            m=msk(T)
            if all(m&e for e in em): L.append(m)
    inedge={frozenset(p) for e in E for p in itertools.combinations(e,2)}
    pairs=[msk(p) for p in itertools.combinations(range(n),2) if frozenset(p) not in inedge]
    G=[(P,Q) for P,Q in itertools.combinations(pairs,2) if not P&Q and not any(T&P and T&Q for T in T0)]
    full=(1<<n)-1
    def bplus(A):
        cov=0
        for T in T1:
            if all(T&p for p in A): cov|=T
        return cov==full
    comp=collections.defaultdict(set)
    for i,j in itertools.combinations(range(len(G)),2):
        A=G[i]+G[j]
        if len(set(A))<4: continue
        if bplus(A): comp[i].add(j); comp[j].add(i); tot['b+ pairs']+=1
    for i in comp:
        for j in comp[i]:
            if j<=i: continue
            for k in comp[i]&comp[j]:
                if k<=j: continue
                A=G[i]+G[j]+G[k]
                if len(set(A))<6: continue
                c=not any(all(T&p for p in A) for T in T1)
                r=rot([G[i],G[j],G[k]])
                tot[(n,'a+b+ triangle','c' if c else 'not c','ROT' if r else 'noROT')]+=1
print("(a)+(b+) triangles:",sorted(tot.items(),key=str))

def shape(X):
    if rot(X): return 'ROT'
    # shared points between pairs of different x's
    sh={}
    for a,b in itertools.combinations(range(3),2):
        s=set()
        for p in X[a]:
            for q in X[b]:
                if p&q: s.add((p,q))
        sh[(a,b)]=len(s)
    if all(sh.values()): return 'L-all-nonROT'
    return 'not all L'
tot2=collections.Counter()
for n,E in cl:
    t=n-alpha(n,E); s=3*n+len(E)-9*t
    if s!=5: continue
    em=[msk(e) for e in E]
    T0=[];T1=[]
    for k,L in ((t,T0),(t+1,T1)):
        for T in itertools.combinations(range(n),k):
            m=msk(T)
            if all(m&e for e in em): L.append(m)
    inedge={frozenset(p) for e in E for p in itertools.combinations(e,2)}
    pairs=[msk(p) for p in itertools.combinations(range(n),2) if frozenset(p) not in inedge]
    G=[(P,Q) for P,Q in itertools.combinations(pairs,2) if not P&Q and not any(T&P and T&Q for T in T0)]
    for i,j,k in itertools.combinations(range(len(G)),3):
        A=G[i]+G[j]+G[k]
        if len(set(A))<6: continue
        if any(all(T&p for p in A) for T in T1): continue
        tot2[(n,shape([G[i],G[j],G[k]]))]+=1
print("(a)+(c) only:",sorted(tot2.items(),key=str))
