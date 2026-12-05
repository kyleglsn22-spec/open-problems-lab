import sys,ast,itertools
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from hg import tau,f7free,linear
from sp import maxdef
from whylib import maxdef_forced
def step(E,u0,a0,nv):
    c=list(range(nv,nv+6)); t1,t2,u1,x1,y1=range(nv+6,nv+11)
    return E+[(t1,c[0],c[5]),(t1,c[1],c[2]),(t1,c[3],c[4]),(t2,c[0],c[3]),(t2,c[1],c[5]),(t2,c[2],c[4]),
             (u0,c[0],c[4]),(a0,c[1],c[4]),(u1,x1,y1),(x1,c[5],c[3]),(y1,c[2],c[3])], nv+11
def tau_with(E,n,S):
    R=[e for e in E if not (set(e)&S)]
    return len(S)+(tau(R,n) if R else 0)
def analyse(E,n,tag):
    t=tau(E,n); deg={}
    for e in E:
        for v in e: deg[v]=deg.get(v,0)+1
    adj=set(frozenset(p) for e in E for p in itertools.combinations(e,2))
    V=[v for v in deg if deg[v]<=2]
    P=[(a,b) for a,b in itertools.combinations(V,2) if frozenset((a,b)) not in adj]
    out=[]
    def met(I):
        for xs in itertools.product(*[P3[i] for i in I]):
            if len(set(xs))<len(xs): continue
            if tau_with(E,n,set(xs))<=t: return True
        return False
    for P3 in itertools.combinations(P,3):
        S=[set(p) for p in P3]
        if len(S[0]|S[1]|S[2])<6: continue
        if any(maxdef_forced(E,S[i]|S[j])>-3 for i,j in ((0,1),(0,2),(1,2))): continue   # hull2 must hold... record separately
        if met((0,1,2)): continue
        u=max(deg)+1; H=E+[(u,)+tuple(p) for p in P3]
        out.append((P3, maxdef_forced(E,S[0]|S[1]|S[2]), f7free(H)))
    return t,out
for l in open(sys.argv[1]):
    n,m,_,rest=l.split(' ',3); n=int(n); E=ast.literal_eval(rest)
    if maxdef(E,n)>-2: continue
    deg={}
    for e in E:
        for v in e: deg[v]=deg.get(v,0)+1
    for e in E:
        for u0 in e:
            if deg[u0]!=1: continue
            for a0 in e:
                if a0==u0: continue
                E2,n2=step(E,u0,a0,n)
                if not (linear(E2) and f7free(E2)) or maxdef(E2,n2)>-2: continue
                t2=tau(E2,n2); phi=3*n2+2*len(E2)-11*t2
                if phi>1: print('phi',phi); continue
                t,out=analyse(E2,n2,'')
                print(n2,len(E2),t2,phi,'blocked(hull2 ok):',len(out),'hull3 values',sorted(set(o[1] for o in out)),'F7free count',sum(o[2] for o in out),flush=True)
