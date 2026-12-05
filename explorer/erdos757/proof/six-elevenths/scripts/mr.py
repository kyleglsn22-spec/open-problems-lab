import sys, itertools
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from hg import tau, f7free, linear
def build(R):
    E=[(0,1,2)]; u0,a0=0,1; nv=3
    for r in range(R):
        c=list(range(nv,nv+6)); t1,t2,u1,x1,y1=range(nv+6,nv+11); nv+=11
        E+= [(t1,c[0],c[5]),(t1,c[1],c[2]),(t1,c[3],c[4]),(t2,c[0],c[3]),(t2,c[1],c[5]),(t2,c[2],c[4]),
             (u0,c[0],c[4]),(a0,c[1],c[4]),(u1,x1,y1),(x1,c[5],c[3]),(y1,c[2],c[3])]
        u0,a0=u1,x1
    return E,nv
def sparse(E,n):
    # check e(S) <= |S|-2 for all S with e(S)>=1: max over S of e(S)-|S| via brute force on edge subsets closure
    best=-99
    m=len(E)
    for k in range(1,m+1):
        for F in itertools.combinations(E,k):
            V=set(v for e in F for v in e)
            if k-len(V)>-2: return False,F
        if k>8: break
    return True,None
for R in ([int(a) for a in sys.argv[1:]] or (1,2)):
    E,n=build(R); t=tau(E,n)
    print(R,n,len(E),t,'lin',linear(E),'f7free',f7free(E),'I11 slack',3*n+2*len(E)-11*t,'A slack',3*n+len(E)-9*t)
import networkx as nx
def maxdef(E,n):
    best=-99
    for f in range(len(E)):
        G=nx.DiGraph()
        for i,e in enumerate(E):
            G.add_edge('s',('e',i),capacity=(10**6 if i==f else 1))
            for v in e: G.add_edge(('e',i),('v',v),capacity=10**9)
        for v in range(n): G.add_edge(('v',v),'t',capacity=1)
        cut,(S,T)=nx.minimum_cut(G,'s','t')
        F=[i for i in range(len(E)) if ('e',i) in S]; V={v for i in F for v in E[i]}
        best=max(best,len(F)-len(V))
    return best
for R in ([int(a) for a in sys.argv[1:]] or (1,2)):
    E,n=build(R); print(R,'max e(S)-|S| =',maxdef(E,n))
