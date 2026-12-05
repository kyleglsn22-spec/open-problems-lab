"""Classification search: local pictures of a tight leafless K-graph around a degree-2 vertex.
Usage: python3 tight_local.py DEPTH [MAXS]. Closes a picture by an impossible set (drop > 15|S|) or an exact set
(drop = 15|S|, recursion)."""
import itertools, sys
def f7copy(E):
    inc={}
    for e in E:
        for v in e: inc.setdefault(v,[]).append(e)
    Es=set(E)
    for r,es in inc.items():
        if len(es)<3: continue
        for a,b,c in itertools.combinations(es,3):
            if len(a|b|c)!=7: continue
            A_=sorted(a-{r});B_=sorted(b-{r});C_=sorted(c-{r})
            for i in (0,1):
              for j in (0,1):
                for k in (0,1):
                  if frozenset((A_[i],B_[j],C_[k])) in Es and frozenset((A_[1-i],B_[1-j],C_[1-k])) in Es: return True
    return False
MAXS=int(sys.argv[2]) if len(sys.argv)>2 else 3
def analyse(E, closed):
    deg={}
    for e in E:
        for v in e: deg[v]=deg.get(v,0)+1
    C=sorted(closed)
    exact=None
    for k in range(1,MAXS+1):
        for S in itertools.combinations(C,k):
            Ss=set(S)
            hit=[e for e in E if e&Ss]
            iso=[v for v in closed if v not in Ss and all(e&Ss for e in E if v in e)]
            d=4*k+3*len(hit)+4*len(iso)
            if d>15*k: return 'over',S
            if d==15*k and exact is None: exact=S
    if exact: return 'exact',exact
    return None
stats={'over':0,'exact':0,'open':0,'f7':0,'nodes':0}
openfails=[]
def search(E, closed, opn, nxt, depth, maxd):
    stats['nodes']+=1
    if f7copy(E): stats['f7']+=1; return
    a=analyse(E,closed)
    if a: stats[a[0]]+=1; return
    if depth>=maxd or not opn:
        stats['open']+=1; openfails.append((E,closed,opn)); return
    v=min(opn)
    deg=lambda u: sum(1 for e in E if u in e)
    c=deg(v)
    for d in range(max(2,c),4):
        k=d-c
        # generate k new edges at v
        def gen(E2, k, nxt2, start):
            if k==0: yield E2,nxt2; return
            nb={u for e in E2 if v in e for u in e}
            cand=[u for u in sorted(opn|set(range(nxt,nxt2))) if u!=v and u not in nb and u not in closed and sum(1 for e in E2 if u in e)<3]
            cand+= [nxt2, nxt2+1]
            for a,b in itertools.combinations(cand,2):
                if b==nxt2+1 and a!=nxt2: continue
                e=frozenset((v,a,b))
                if any(len(e&f)>1 for f in E2): continue
                key=tuple(sorted((a,b)))
                if key<start: continue
                n2=max(nxt2, max(a,b)+1)
                yield from gen(E2+[e], k-1, n2, key)
        for E2,n2 in gen(E,k,nxt,(-1,-1)):
            newv=set(range(nxt,n2))
            opn2=(opn|newv|{u for e in E2 for u in e})-closed-{v}
            search(E2, closed|{v}, opn2, n2, depth+1, maxd)
x=0
E=[frozenset((0,1,2)),frozenset((0,3,4))]
md=int(sys.argv[1])
search(E,{0},{1,2,3,4},5,0,md)
print(stats)
import collections
c=collections.Counter()
for E,cl,op in openfails:
    deg=collections.Counter(v for e in E for v in e)
    c[tuple(sorted(deg[v] for v in cl))]+=1
print(c.most_common(8))
for E,cl,op in openfails[:3]: print(sorted(tuple(sorted(e)) for e in E),'closed',sorted(cl))
