import itertools
import p2_cert as c
c.DIV=2   # Claim 4 context: H may have other leaves, so only floor(N/2) is sound
x,v1,v2,z=10,11,12,13
base=[frozenset(s) for s in [(0,3,4),(0,5,6),(1,3,5),(2,4,6)]]   # S0=(0,1,2) added, M=135 isolated in H3-r
worst=None
S0=[0,1,2]
cfgs=[]
for a,b in itertools.permutations(S0,2):
    cc=[v for v in S0 if v not in (a,b)][0]
    cfgs.append([frozenset({v1,a,b}),frozenset({v2,cc,z})])       # |S|=4
    cfgs.append([frozenset({v1,a,z}),frozenset({v2,b,cc})])
    for sh in (a,b):
        cfgs.append([frozenset({v1,a,b}),frozenset({v2,sh,cc})])  # |S|=3
for ee in cfgs:
    E=base+[frozenset({x,v1,v2})]+ee
    if any(len(p&q)>1 for p,q in itertools.combinations(E,2)): continue
    D={}
    for e in E:
        for v in e: D[v]=D.get(v,0)+1
    if max(D.values())>3: continue
    # 1,3,5 must have degree 2 in H3 = H - {v1,v2} + S0
    if not all(D[v]-sum(v in e for e in ee)+(1 if v in S0 else 0)==2 for v in (1,3,5)): continue
    bvs=[v for v in (2,4,6,z) if v in D]
    for od in itertools.product(*[[0,1] if v!=z else [1,2] for v in bvs]):
        outdeg={v:k for v,k in zip(bvs,od) if k and D[v]+k<=3}
        if not outdeg and z not in D: continue
        bv=c.best(E,outdeg,kmax=6)
        if worst is None or bv[0]<worst[0][0]: worst=(bv,sorted(map(sorted,ee)),od); print(worst)
print('worst',worst)
