import itertools
outs={0:[4,5],1:[7],2:[4,5],3:[1,7],4:[0,1,2],5:[],6:[2,3],7:[3,5]}
S=[0,1,2]
def it(f,k,x):
    for _ in range(k):
        if x is None: return None
        x=f[x]
    return x
cnt=0
for xs in itertools.product(*[[None]+outs[v] for v in range(8)]):
    f=list(xs)
    ok = all(f[s] is None or all(f[u]!=s for u in range(8)) for s in S)
    ok = ok and all(not(f[u] is not None and f[u]==f[w]) for u in range(8) for w in range(8) if u<w)
    ok = ok and all(it(f,k,s)!=t for s in S for t in S if s!=t for k in range(8))
    ok = ok and all(any(it(f,k,s)==v or it(f,k,v)==s for s in S for k in range(8)) for v in range(8))
    if ok: print("SAT",f); cnt+=1
print("total",cnt)
