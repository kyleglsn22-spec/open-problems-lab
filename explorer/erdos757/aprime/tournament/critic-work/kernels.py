import collections, time
from misc_fn import classes
from itertools import combinations as comb
def cheap_patch(n,E,five=()):
    rest=[u for u in range(n) if u not in five]
    for r in range(1,6):
        for I in comb(rest,r):
            Is=set(I); unmet=set()
            for e in E:
                if not Is&set(e): unmet|=set(e)
            Y=[u for u in rest if u not in unmet]
            eY=sum(1 for e in E if set(e)&set(Y))
            if 9*r<=3*len(Y)+eY: return (len(Y),eY,r)
    return None
out=collections.Counter(); t0=time.time()
for cell,E in classes(8,19):
    n=cell[0]; s=3*n+len(E)-9*cell[2]
    if s!=1: continue
    cp=cheap_patch(n,E)
    out[(cell,'has cheap patch (|I|<=5)' if cp else 'PATCH-FREE')]+=1
    if time.time()-t0>200: print('time cap'); break
for k in sorted(out,key=str): print(k,out[k])
