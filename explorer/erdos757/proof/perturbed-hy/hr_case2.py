import itertools
import p2_cert as c
c.DIV=2   # Claim 4 context: H may have other leaves, so only floor(N/2) is sound
x,v1,v2,z=10,11,12,13
base=[frozenset(s) for s in [(0,1,2),(0,3,4),(0,5,6),(2,4,6)]]
worst=None
for a,b,cc in itertools.permutations([1,3,5]):
  E=base+[frozenset({x,v1,v2}),frozenset({v1,a,b}),frozenset({v2,cc,z})]
  for od in itertools.product([0,1],[0,1],[0,1],[1,2]):
    outdeg={2:od[0],4:od[1],6:od[2],z:od[3]}
    outdeg={k:v for k,v in outdeg.items() if v}
    bv=c.best(E,outdeg,kmax=6)
    if worst is None or bv[0]<worst[0][0]: worst=(bv,(a,b,cc),od); print(worst)
