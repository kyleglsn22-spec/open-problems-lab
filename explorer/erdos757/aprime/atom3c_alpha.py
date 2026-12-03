"""757-68: shape (alpha) search (ATOM3C section 9). Usage: python3 make_classes_pkl.py 12 cl12.pkl; python3 atom3c_alpha.py cl12.pkl
For each connected slack-5 class (as M-prime), adds x1, x2, x3 with two disjoint pairs each, pencils k_i y x_i and g = k1k2k3,
keeps configurations with tau(H) = tau(M) + 4 and tests H for membership in Q. Data, not a proof.
Also counts forced points of the 12-point slack-7 classes (side check for section 5).
"""
# Shape (alpha) search: M' connected, slack 5; x1,x2,x3 each with two disjoint pairs in M'.
import pickle, sys, itertools, collections
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from aprime_core import alpha, H, has_f7
cl=pickle.load(open(""+sys.argv[1]+"","rb"))
def inQ(n,E):
    h=H(n)
    for e in E:
        e=tuple(sorted(e))
        if not(h.linear_ok(e) and h.sparse_ok(e)): return False
        h.add(e)
        if not h.q8_ok(e): return False
    return not has_f7(h)
def msk(s): 
    m=0
    for v in s: m|=1<<v
    return m
tot=collections.Counter()
for n,E in cl:
    a=alpha(n,E); t=n-a; s=3*n+len(E)-9*t
    if s==7 and n==12:
        MT=[set(T) for T in itertools.combinations(range(n),t) if all(set(T)&set(e) for e in E)]
        tot[('side: 12-pt slack-7, forced points',n-len(set().union(*MT)))]+=1
    if s!=5: continue
    tot[(n,'M')]+=1
    em=[msk(e) for e in E]
    T0=[];T1=[]
    for k,L in ((t,T0),(t+1,T1)):
        for T in itertools.combinations(range(n),k):
            m=msk(T)
            if all(m&e for e in em): L.append(m)
    inedge={frozenset(p) for e in E for p in itertools.combinations(e,2)}
    pairs=[msk(p) for p in itertools.combinations(range(n),2) if frozenset(p) not in inedge]
    G=[(P,Q) for P,Q in itertools.combinations(pairs,2) if not P&Q and not any(T&P and T&Q for T in T0)]
    tot[(n,'good pp')]+=len(G)
    def meets(T,X): return all(T&p for p in X)
    comp=collections.defaultdict(set)
    for i,j in itertools.combinations(range(len(G)),2):
        A=G[i]+G[j]
        if len(set(A))<4: continue
        if any(meets(T,A) for T in T0): continue  # would give tau(H) smaller
        if not any(meets(T,A) for T in T1): continue  # Delta_ij<=1 needed
        comp[i].add(j); comp[j].add(i); tot[(n,'pairwise ok')]+=1
    for i in comp:
        for j in comp[i]:
            if j<=i: continue
            for k in comp[i]&comp[j]:
                if k<=j: continue
                A=G[i]+G[j]+G[k]
                if len(set(A))<6: continue
                if any(meets(T,A) for T in T1): continue
                tot[(n,'triangles')]+=1
                x=[n,n+1,n+2]; y=n+3; kk=[n+4,n+5,n+6]
                HE=[tuple(e) for e in E]
                for l,(P,Q) in enumerate((G[i],G[j],G[k])):
                    for R in (P,Q): HE.append((x[l],)+tuple(v for v in range(n) if R>>v&1))
                    HE.append((kk[l],y,x[l]))
                HE.append(tuple(kk)); N=n+7
                if N-alpha(N,HE)!=t+4: tot[(n,'tau bad')]+=1; continue
                tot[(n,'tau ok')]+=1
                print("TAU-OK",E,[[v for v in range(n) if R>>v&1] for R in G[i]+G[j]+G[k]],"inQ",inQ(N,HE),flush=True)
                if inQ(N,HE): tot[(n,'HIT')]+=1; print("HIT",flush=True)
print("FINAL",sorted(tot.items(),key=str))
